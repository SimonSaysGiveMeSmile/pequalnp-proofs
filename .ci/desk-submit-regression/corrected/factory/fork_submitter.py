"""Open one upstream PR for a prepared submit branch with a renewed desk assignment."""
import fcntl
import hashlib
import html
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from urllib.parse import parse_qs, urlsplit

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import racemon

LOG = HERE / "fork_submitter.log"
STOP = HERE / "STOP"
UP = "open-goat/pequalnp-proofs"
ME = racemon.ME
FORK = ME + "/pequalnp-proofs"
STEP = re.compile(r"L-[a-z]+-\d+")
LEASE = re.compile(r"^Lease:[ \t]*([\da-fA-F]{8}(?:-[\da-fA-F]{4}){3}-[\da-fA-F]{12})[ \t]*$", re.M)


def gh(*args, timeout=60):
    result = subprocess.run(["gh", *args], capture_output=True, text=True, timeout=timeout)
    return result.returncode, (result.stdout + result.stderr).strip()


def log(**fields):
    fields["t"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    with LOG.open("a") as out:
        out.write(json.dumps(fields) + "\n")


def history():
    done = set()
    retired = set()
    if LOG.exists():
        with LOG.open() as events:
            for line in events:
                try:
                    event = json.loads(line)
                except ValueError:
                    continue
                if (event.get("event") == "pr_create" and event.get("rc") == 0
                        and re.search(r"https://github\.com/open-goat/pequalnp-proofs/pull/\d+", event.get("out", ""))):
                    done.add(event.get("step"))
                if event.get("event") == "retired_lease":
                    retired.add(event["fingerprint"])
    return done, retired


def prepared(step):
    number = step.rsplit("-", 1)[1]
    path = f"/{UP}/compare/main...{ME}:pequalnp-proofs:submit/{step}"
    forms = sorted(Path("/private/tmp").glob(f"pisnp*{number}*open-pr.html"),
                   key=lambda file: file.stat().st_mtime, reverse=True)
    for form in forms:
        try:
            content = form.read_text()
        except (OSError, UnicodeError):
            continue
        for href in re.findall(r'''href=["']([^"']+)["']''', content, re.I):
            url = urlsplit(html.unescape(href))
            if (url.scheme, url.netloc, url.path) != ("https", "github.com", path):
                continue
            query = parse_qs(url.query)
            if query.get("title") != [step]:
                continue
            body = query.get("body", [""])[0]
            leases = LEASE.findall(body)
            if len(leases) == 1:
                return body, leases[0]
    return None


def branches():
    result = subprocess.run(["git", "ls-remote", "https://github.com/" + FORK, "refs/heads/submit/*"],
                            capture_output=True, text=True, timeout=20)
    if result.returncode:
        return None
    prefix = "refs/heads/submit/"
    steps = set()
    for line in result.stdout.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[1].startswith(prefix):
            step = parts[1][len(prefix):]
            if STEP.fullmatch(step):
                steps.add(step)
    return steps


def publish(step, retired):
    if STOP.exists() or racemon.pause_left():
        return "submission paused"
    with racemon.publication(step) as reservation:
        if reservation is None:
            return "another worker already owns or published this pull request"
        return publish_reserved(step, retired, reservation)


def publish_reserved(step, retired, reservation):
    form = prepared(step)
    if form is None:
        return "waiting for prepared lease"
    body, lease = form
    fingerprint = hashlib.sha256(lease.encode()).hexdigest()
    if fingerprint in retired:
        return "desk withdrew this lease"
    # Check the exact fork head across open and closed PRs, including a PR with an edited title.
    rc, result = gh("api", "--method", "GET", f"repos/{UP}/pulls", "-f", "state=all",
                    "-f", f"head={ME}:submit/{step}", "-F", "per_page=1", "--jq", ".[0].number // empty")
    if rc:
        return "GitHub branch lookup unavailable"
    if result.isdecimal():
        return "already published"
    if result:
        return "unexpected GitHub branch lookup"
    reason = racemon.before_pr(step, lease)
    if reason:
        if reason == "lease renewal HTTP 410":
            log(step=step, event="retired_lease", fingerprint=fingerprint)
            retired.add(fingerprint)
        return reason
    if STOP.exists() or racemon.pause_left():
        return "submission paused"
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8") as message:
        message.write(body)
        message.flush()
        rc, result = gh("pr", "create", "-R", UP, "--base", "main", "--head", f"{ME}:submit/{step}",
                        "--title", step, "--body-file", message.name)
    if rc:
        # Creation can succeed remotely even if the client loses the response.
        # The next attempt always checks the exact upstream head again.
        log(step=step, event="pr_create", rc=rc, out=result.replace(lease, "[private]")[-300:])
        return "GitHub PR creation deferred"
    url = racemon.remember_pr(reservation, rc, result)
    if not url:
        log(step=step, event="pr_create_unconfirmed")
        return "GitHub PR creation unconfirmed"
    log(step=step, event="pr_create", rc=0, out=url)
    return "published"


def main():
    with (HERE / "fork_submitter.lock").open("a") as lock:
        try:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        done, retired = history()
        retry = {}
        previous = {}
        branch_lookup_ok = None
        while not STOP.exists():
            try:
                left = racemon.pause_left()
                if left:
                    time.sleep(min(left, 30))
                    continue
                current = branches()
                if (current is not None) != branch_lookup_ok:
                    branch_lookup_ok = current is not None
                    log(event="branch_lookup", available=branch_lookup_ok)
                if current is None:
                    time.sleep(10)
                    continue
                for step in sorted(current - done):
                    if STOP.exists():
                        break
                    if time.monotonic() < retry.get(step, 0):
                        continue
                    result = publish(step, retired)
                    if result in ("published", "already published") or result.startswith("existing MERGED PR"):
                        done.add(step)
                    else:
                        retry[step] = time.monotonic() + 60
                    if result != previous.get(step) and result != "published":
                        log(step=step, event="submission_state", reason=result)
                    previous[step] = result
            except (OSError, ValueError, subprocess.SubprocessError) as exc:
                log(event="error", err=type(exc).__name__)
                time.sleep(8)
            time.sleep(1)


if __name__ == "__main__":
    main()
