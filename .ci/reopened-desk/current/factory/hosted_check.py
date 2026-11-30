"""Run the native Lean checker on the owner's fork, retaining its original .checked file."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
FORK = "SimonSaysGiveMeSmile/pequalnp-proofs"
WORKFLOW = ".github/workflows/verify-one-assigned-proof.yml"
OWNER = "SimonSaysGiveMeSmile"
EMAIL = "92263198+SimonSaysGiveMeSmile@users.noreply.github.com"


def command(args, cwd, timeout=90, data=None, env=None):
    return subprocess.run(args, cwd=cwd, input=data, capture_output=True, check=True, timeout=timeout, env=env).stdout


def metadata(gap):
    unit, module = gap["id"], gap["module"]
    suffix = unit.replace("-", "_")
    allowed = (suffix, "V" + suffix[1:] + r"__k\d+")
    name = module.removeprefix("PEqualNP.Outside.")
    if not re.fullmatch(r"L-[a-z]+-\d+", unit) or not any(re.fullmatch(a, name) for a in allowed):
        raise ValueError("unexpected proof module")
    file = "lean/PEqualNP/Outside/" + name + ".lean"
    if gap["file"] != file or module != "PEqualNP.Outside." + name:
        raise ValueError("unexpected proof path")
    imports = gap.get("imports") or ["PEqualNP.Defs"]
    if isinstance(imports, str):
        imports = json.loads(imports.replace("'", '"'))
    if not isinstance(imports, list) or not all(isinstance(x, str) for x in imports):
        raise ValueError("unexpected import list")
    term = gap.get("statement")
    if gap.get("kind") == "value" and isinstance(gap.get("value"), int):
        if name != "V" + suffix[1:] + "__k" + str(gap["value"]):
            raise ValueError("the value differs from the module name")
        term = gap["template"].replace("@@VALUE@@", str(gap["value"]))
    if not isinstance(term, str) or not term.strip():
        raise ValueError("the desk has not supplied a proposition")
    return dict(id=unit, file=file, module=module, statement=term, imports=imports)


def prepare(wt, gap, proof, base_ref="refs/remotes/upstream/main"):
    """Build a deterministic fork-only commit without touching the caller's checkout or index."""
    gap = metadata(gap)
    def git(*args, data=None, env=None):
        return command(["git", *args], wt, data=data, env=env).decode().strip()
    parent = git("rev-parse", base_ref)
    if git("ls-tree", parent, "--", gap["file"]):
        raise ValueError("the base already contains this proof")
    files = {gap["file"]: proof, ".github/desk-proof.json": json.dumps(gap, ensure_ascii=False).encode(),
             WORKFLOW: (HERE / "hosted-check.yml").read_bytes()}
    date = git("show", "-s", "--format=%cI", parent)
    with tempfile.TemporaryDirectory() as folder:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(folder) / "index"), GIT_AUTHOR_NAME=OWNER,
                   GIT_COMMITTER_NAME=OWNER, GIT_AUTHOR_EMAIL=EMAIL, GIT_COMMITTER_EMAIL=EMAIL,
                   GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date)
        git("read-tree", parent, env=env)
        for path, data in files.items():
            blob = git("hash-object", "-w", "--stdin", data=data)
            git("update-index", "--add", "--cacheinfo", "100644," + blob + "," + path, env=env)
        tree = git("write-tree", env=env)
        commit = git("commit-tree", tree, "-p", parent, "-m", "Check " + gap["id"] + " on the owner's runner", env=env)
    return commit, "ci/desk-proof/" + gap["id"] + "/" + commit[:16]


def read_receipt(folder, gap, commit, proof):
    found = json.loads((folder / "checked.json").read_bytes())
    expected = dict(original_sha256=hashlib.sha256(proof).hexdigest(), commit=commit, unit=gap["id"])
    if found != expected:
        raise ValueError("artifact belongs to a different proof")
    cleaned = (folder / "proof.lean").read_bytes()
    receipt = (folder / "native-receipt.txt").read_bytes()
    line = hashlib.sha256(cleaned).hexdigest() + " " + gap["file"]
    if receipt.decode().rstrip("\n") != line:
        raise ValueError("native receipt does not match the checked bytes")
    return cleaned, receipt


def verify(wt, gap, *, install=False, timeout=1800, source_bytes=None):
    """install=True copies the actual hosted receipt into a currently assigned worktree."""
    wt = Path(wt)
    try:
        gap = metadata(gap)
        source = wt / gap["file"]
        original = source.read_bytes() if source_bytes is None else source_bytes
        commit, branch = prepare(wt, gap, original)
        command(["git", "push", "https://github.com/" + FORK + ".git", commit + ":refs/heads/" + branch], wt)
        end = time.monotonic() + timeout
        while time.monotonic() < end:
            data = command(["gh", "api", "--method", "GET", "repos/" + FORK + "/actions/runs",
                            "-f", "head_sha=" + commit, "-f", "branch=" + branch, "-F", "per_page=10"], wt)
            runs = json.loads(data)["workflow_runs"]
            job = next((r for r in runs if r["head_sha"] == commit and r["path"] == WORKFLOW), None)
            if job and job["status"] == "completed":
                if job["conclusion"] != "success":
                    return 1, "Hosted check " + str(job["conclusion"]) + " " + job["html_url"]
                break
            time.sleep(15)
        else:
            return 124, "hosted checker is still in the queue"
        if install:
            with tempfile.TemporaryDirectory() as folder:
                command(["gh", "run", "download", str(job["id"]), "-R", FORK, "-n", "verified-proof", "-D", folder], wt)
                cleaned, receipt = read_receipt(Path(folder), gap, commit, original)
            current = json.loads((wt / ".pnp" / (gap["id"] + ".json")).read_bytes())["gap"]
            if metadata(current) != gap or source.read_bytes() != original:
                return 1, "the assignment or its source changed during hosted verification"
            source.write_bytes(cleaned)
            (wt / ".pnp" / (gap["id"] + ".checked")).write_bytes(receipt)
        return 0, "it builds. Hosted native checker accepted " + job["html_url"]
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        return 1, "hosted check failed: " + type(exc).__name__ + " " + str(exc)[:300]


def assigned(wt, unit):
    try:
        grant = json.loads((Path(wt) / ".pnp" / (unit + ".json")).read_bytes())["gap"]
        if grant["id"] != unit:
            return 1, "assignment names a different unit"
    except (OSError, ValueError, TypeError, KeyError):
        return 1, "the native assignment is unavailable"
    return verify(wt, grant, install=True)
