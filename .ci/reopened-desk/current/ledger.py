"""Shared step ledger + pre-lease gate for every agent on handle SimonSaysGiveMeSmile (Claude workers, pipeline, Codex).

Why: we redid work because lessons lived only in prose (refute twins drawn 28x, PG(2,3) leased 3x,
our own workers leasing the same step). This file is the machine-checked memory.

  python3 pipeline/ledger.py gate <STEP> [--actor NAME] [--allow-refute] [--no-net] [--have-proof]
      exit 0 = OK to lease/work, exit 1 = refused (reason printed). Run BEFORE any lease or any
      search effort on a step. Passing the gate records a 'triaged' claim so other workers skip it for 60 min.
  python3 pipeline/ledger.py record <STEP> <action> [--verdict V] [--reason TEXT] [--actor NAME] [--evidence JSON]
      action: triaged|leased|released|built|checked|submitted|merged|lost|note
      verdict: winnable|lost|false_side|research|crowded|needs_generator|refuted_by_sat|true_by_sat
  python3 pipeline/ledger.py show <STEP>        all rows for a step (and its family)
  python3 pipeline/ledger.py fam <STEP>         family key

Data: pipeline/ledger.jsonl (append-only), pipeline/cache/<STEP>/ for SAT results / witnesses / certificates.
"""
import json, os, re, subprocess, sys, time, fcntl
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
LEDGER = os.path.join(HERE, "ledger.jsonl")
GAPS = os.path.join(HERE, "gaps.json")
REPO = os.path.join(os.path.dirname(HERE), "pequalnp-proofs")
DEAD = {"research", "false_side", "lost", "needs_generator", "refuted_by_sat", "crowded"}
FAMILY_DEAD = {"research", "needs_generator"}  # verdicts that also block other rows of the same family
REFUTE = ("It is false that", "False:", "¬ (", "¬(")
CLAIM_SECS = 3600


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%S%z")


def leased_unit(status, output):
    """Read the unit ID from a successful current or legacy pnp.sh next receipt."""
    if status != 0 or not re.search(r"^LEASE[ \t]+\S", output, re.M):
        return None
    label = re.search(r"^(?:UNIT|STEP)[ \t]+(L-[a-z]+-[0-9]+)(?=\s|$)", output, re.M)
    return label.group(1) if label else None


def returned_lease(worktree, unit, assignment=None):
    """The desk can replay a held lease, even with --another at account capacity."""
    tree = Path(worktree).resolve()
    relative = Path(".pnp") / (unit + ".json")
    if assignment is None:
        try:
            assignment = json.loads((tree / relative).read_text())
        except (OSError, ValueError):
            return False
    note = (assignment.get("note") or "").casefold()
    if "already hold this" in note or "hold as many" in note:
        return True
    token = (assignment.get("lease") or {}).get("id")
    if token:
        for path in tree.parent.glob("*/" + relative.as_posix()):
            if path.parent.parent == tree:
                continue
            try:
                other = json.loads(path.read_text())
            except (OSError, ValueError):
                continue
            if (other.get("lease") or {}).get("id") == token:
                return True
    return False


def rows():
    if not os.path.exists(LEDGER):
        return []
    out = []
    for l in open(LEDGER):
        try:
            out.append(json.loads(l))
        except Exception:
            pass
    return out


def gaps():
    if not os.path.exists(GAPS) or time.time() - os.path.getmtime(GAPS) > 600:
        tmp = f"{GAPS}.{os.getpid()}.tmp"
        subprocess.run(["curl", "-sf", "--max-time", "60", "-o", tmp,
                        "https://data.pequalnp.com/data/desk/gaps.json"])
        try:
            # install only a complete, parseable download (a curl timeout left truncated files)
            json.loads(open(tmp, "rb").read().decode("utf-8", "replace"), strict=False)
            os.replace(tmp, GAPS)
        except Exception:
            if os.path.exists(tmp):
                os.remove(tmp)
    d = json.loads(open(GAPS, "rb").read().decode("utf-8", "replace"), strict=False)
    d = d["gaps"] if isinstance(d, dict) else d
    return {r["id"]: r for r in d}


def family_key(row):
    t = (row.get("title") or "") or (row.get("statement") or "")[:300]
    for p in REFUTE:
        if t.startswith(p):
            t = t[len(p):].lstrip(" :")
    return re.sub(r"\s+", " ", re.sub(r"\d+", "#", t)).strip()[:160]


def append(rec):
    rec.setdefault("ts", now())
    with open(LEDGER, "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")
        fcntl.flock(f, fcntl.LOCK_UN)


def unwrap_term(tokens):
    while len(tokens) >= 2 and tokens[0] == "(" and tokens[-1] == ")":
        depth = 0
        for index, token in enumerate(tokens):
            depth += (token == "(") - (token == ")")
            if depth == 0:
                break
        if index != len(tokens) - 1 or depth:
            break
        tokens = tokens[1:-1]
    return tokens


def opposite_statements(left, right):
    if left.get("statement") and right.get("statement"):
        a, b = (unwrap_term(re.findall(r"\w+|[^\w\s]", r["statement"])) for r in (left, right))
        for negative, positive in ((a,b), (b,a)):
            if not negative or negative[0] not in ("¬", "Not") or not positive:
                continue
            arg = negative[1:]
            bare = unwrap_term(arg)
            # An unparenthesized negation can bind only the first operand of a connective.
            if bare == positive and (bare != arg or len(bare) == 1 or bare[0] in ("∀", "∃")):
                return True
        return False
    titles = [" ".join((r.get("title") or "").split()).casefold() for r in (left, right)]
    for negative, positive in (titles, titles[::-1]):
        if positive and any(negative.startswith(marker) and negative[len(marker):].lstrip(": ") == positive
                            for marker in ("it is false that:", "it is false that ", "false:")):
            return True
    return False


def twin_of(step, g):
    """Return an adjacent step in the same program only when its proposition is the opposite."""
    r = g.get(step)
    program, _, suffix = step.rpartition("-")
    if not r or not program or not suffix.isdecimal():
        return None
    n = int(suffix)
    for cand in (f"{program}-{n-1}", f"{program}-{n+1}"):
        c = g.get(cand)
        if c and opposite_statements(r, c):
            return cand
    return None


def proof_prs(step, include_closed=False):
    """Return PRs that change the exact proof file, or None when GitHub cannot say."""
    proof_file = "lean/PEqualNP/Outside/" + step.replace("-", "_") + ".lean"
    title = re.compile(r"(?<![\w-])" + re.escape(step) + r"(?![\w-])")
    try:
        result = subprocess.run(
            ["gh", "pr", "list", "--repo", "open-goat/pequalnp-proofs", "--state", "all",
             "--search", f"{step} in:title", "--json", "number,state,title,author,files", "--limit", "100"],
            capture_output=True, text=True, timeout=60,
        )
        if result.returncode:
            return None
        pulls = json.loads(result.stdout)
    except (OSError, ValueError, subprocess.SubprocessError):
        return None
    if not isinstance(pulls, list):
        return None
    matched = []
    for pull in pulls:
        if not isinstance(pull, dict) or not isinstance(pull.get("title"), str):
            return None
        if not title.search(pull["title"]):
            continue
        state = pull.get("state")
        if state not in ("OPEN", "CLOSED", "MERGED"):
            return None
        if state == "CLOSED" and not include_closed:
            continue
        files = pull.get("files")
        if not isinstance(files, list) or not all(isinstance(f, dict) and isinstance(f.get("path"), str) for f in files):
            return None
        if any(f["path"] == proof_file for f in files):
            author = pull.get("author")
            if not isinstance(author, dict) or not isinstance(author.get("login"), str):
                return None
            matched.append(pull)
    return matched


def open_prs(step):
    return proof_prs(step) or []


def desk_state(step, full=False):
    p = subprocess.run(["curl", "-s", "--max-time", "15", f"https://pequalnp.com/desk/step?gap={step}"],
                       capture_output=True, text=True)
    try:
        d = json.loads(p.stdout)
        return (d.get("state"), d.get("holders")) if full else d.get("state")
    except Exception:
        return (None, None) if full else None


def gate(step, actor, allow_refute=False, net=True, have_proof=False):
    """have_proof: we hold a machine-verified proof, so research/truth-unknown heuristics are skipped (safety checks stay)."""
    g = gaps()
    r = g.get(step)
    led = rows()
    if r is None:
        return False, "step not in gaps.json (withdrawn, not offered, or wrong id)"
    fam = family_key(r)
    title = r.get("title") or ""
    # 1. ledger verdicts on this step or its family
    retracted_races = {
        x["evidence"]["prior_ts"] for x in led if x.get("step") == step and
        x.get("action") == "race_retracted" and isinstance(x.get("evidence"), dict)
        and x["evidence"].get("prior_ts")
    }
    generator_ready = False
    for x in reversed(led):
        if (x.get("step") == step and x.get("actor") == "racemon" and x.get("action") == "lost"
                and x.get("ts") in retracted_races):
            continue
        if x.get("family") == fam:
            if x.get("actor") == actor and x.get("action") == "generator_ready":
                generator_ready = True
            if generator_ready and x.get("verdict") == "needs_generator":
                continue
        if x.get("step") == step and x.get("verdict") in (DEAD - {"research", "false_side", "crowded", "needs_generator"} if have_proof else DEAD):
            return False, f"ledger: {step} already judged {x['verdict']} by {x.get('actor')} at {x.get('ts')}: {x.get('reason','')}"
        if not have_proof and x.get("family") == fam and x.get("verdict") in FAMILY_DEAD and x.get("step") != step:
            return False, f"ledger: family judged {x['verdict']} on {x['step']} ({x.get('reason','')}); family key: {fam}"
    # 2. claimed/touched by another of our actors recently
    t0 = time.time()
    for x in led:
        if x.get("step") != step or x.get("actor") == actor:
            continue
        try:
            ts = time.mktime(time.strptime(x["ts"][:19], "%Y-%m-%dT%H:%M:%S"))
        except Exception:
            continue
        if t0 - ts < CLAIM_SECS and x.get("action") in ("triaged", "leased", "built", "checked"):
            return False, f"ledger: {x.get('actor')} {x['action']} this step at {x['ts']} (claim lasts 60 min)"
    # 3. refute twins / row metadata
    if title.startswith(REFUTE) and not allow_refute:
        return False, "refute twin (2% of merges; positives usually already PR'd). Use --allow-refute only with own SAT evidence that this side is true"
    if int(r.get("pr_open") or 0) or (r.get("pr_numbers") not in (None, "[]", [])):
        return False, f"gaps.json lists PRs {r.get('pr_numbers')}"
    blob = " ".join(str(r.get(k) or "") for k in ("unlocks", "context", "sketch"))
    if have_proof:
        pass
    elif "one gate smaller than the best we know" in blob or "below the best known" in blob:
        return False, "row asks for one below the best known bound (truth unknown; 0 of 13 such attempts produced anything)"
    if not have_proof and str(r.get("level")) == "open" and str(r.get("answer_known")) == "False":
        return False, "level=open and answer_known=False: research-level, truth not known to the desk"
    tw = twin_of(step, g)
    # 4. on main already
    if os.path.exists(os.path.join(REPO, r.get("file") or "/nonexistent")):
        subprocess.run(["git", "-C", REPO, "fetch", "-q", "upstream", "main"], timeout=120)
    if subprocess.run(["git", "-C", REPO, "cat-file", "-e", f"upstream/main:{r.get('file')}"],
                      capture_output=True).returncode == 0:
        return False, "file already on upstream/main"
    if net:
        prs = open_prs(step)
        if prs:
            return False, f"open/merged PR exists: {[p['number'] for p in prs]}"
        if tw:
            tp = open_prs(tw)
            if tp:
                return False, f"opposite row {tw} has PR {[p['number'] for p in tp]}: this side is lost or false"
        st, holders = desk_state(step, full=True)
        cap = int(r.get("parallel") or 1)
        if have_proof and st == "leased" and holders is not None and holders < cap:
            pass  # rows allow `parallel` holders; with a finished proof, next --proof-of can still lease
        elif st not in ("open", None):
            return False, f"desk state {st}" + (f" ({holders}/{cap} holders)" if holders is not None else "")
    append({"step": step, "family": fam, "twin_of": tw, "actor": actor, "action": "triaged", "verdict": "winnable",
            "reason": "passed gate"})
    return True, f"OK (family: {fam}; twin: {tw})"


def main():
    a = sys.argv[1:]
    if not a:
        print(__doc__)
        return 2

    def opt(name, default=None):
        return a[a.index(name) + 1] if name in a else default
    cmd, step = a[0], (a[1] if len(a) > 1 else None)
    actor = opt("--actor", os.environ.get("PNP_ACTOR", "claude"))
    if cmd == "gate":
        ok, why = gate(step, actor, "--allow-refute" in a, "--no-net" not in a, "--have-proof" in a)
        print(("PASS " if ok else "REFUSED ") + step + ": " + why)
        return 0 if ok else 1
    if cmd == "record":
        g = gaps()
        r = g.get(step) or {}
        ev = opt("--evidence")
        append({"step": step, "family": family_key(r) if r else None, "actor": actor, "action": a[2],
                "verdict": opt("--verdict"), "reason": opt("--reason", ""),
                "evidence": json.loads(ev) if ev else None})
        print("recorded")
        return 0
    if cmd in ("show", "fam"):
        g = gaps()
        fam = family_key(g[step]) if step in g else None
        if cmd == "fam":
            print(fam)
            return 0
        for x in rows():
            if x.get("step") == step or (fam and x.get("family") == fam):
                print(json.dumps(x, ensure_ascii=False))
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
