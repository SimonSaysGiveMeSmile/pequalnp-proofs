"""Race monitor: drop our work on any step that someone else has already submitted.

Every CYCLE seconds:
  active steps = (a) live leases in any worktree's .pnp/<ID>.json (expires_at in the future), plus
                 (b) ledger rows by our actors in the last 3 h whose latest action is triaged/leased/built/checked.
  For each active step: GitHub PR by ANOTHER author (open or merged) changing its exact proof file, or desk state
  not_open / pr_open / resting_after_submit  ->  RACED.
  On RACED: ledger record (action lost, verdict lost) so every gate refuses it; write pipeline/raced/<ID>;
            if we hold a live lease: tools/pnp.sh release <ID> other from that worktree, and stop its
            heartbeat (pkill -f on the exact 'beat <ID>' command only).
Never touches a step for which WE already have a PR.  Stop: touch pipeline/RACEMON_STOP.  Log: pipeline/racemon.log
When a competing PR closes unmerged and the desk offers the step again, clear its old loss record.
"""
import glob, json, os, re, subprocess, sys, time
import fcntl
import math
import tempfile
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import ledger

ME = "SimonSaysGiveMeSmile"
CYCLE = 120
STOP = os.path.join(HERE, "RACEMON_STOP")
LOG = os.path.join(HERE, "racemon.log")
RACED = os.path.join(HERE, "raced")
DESK_PAUSE = Path(HERE) / "desk_retry_until"
PUBLICATIONS = Path(HERE) / "publication_receipts"
CHECKOUTS = [os.path.join(ROOT, "pequalnp-proofs"), os.path.join(ROOT, "pequalnp-proofs-codex")] + \
    sorted(glob.glob(os.path.join(ROOT, "wt[0-9]*")))
ACTIVE = {"triaged", "leased", "built", "checked"}
DONE = {"submitted", "released", "lost", "merged"}
RACED_STATES = {"not_open", "pr_open", "resting_after_submit", "checked", "refuted", "withdrawn"}


def log(**kw):
    kw["t"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    with open(LOG, "a") as f:
        f.write(json.dumps(kw) + "\n")


def live_leases():
    out = {}
    now = time.time()
    for co in CHECKOUTS:
        for f in glob.glob(os.path.join(co, ".pnp", "*.json")):
            try:
                d = json.load(open(f))
                sid = d["gap"]["id"]
                exp = d["lease"]["expires_at"]
                t = time.mktime(time.strptime(exp[:19], "%Y-%m-%dT%H:%M:%S")) - time.timezone
                if t > now:
                    out[sid] = co
            except Exception:
                pass
    return out


def ledger_active():
    last = {}
    cutoff = time.time() - 3 * 3600
    for x in ledger.rows():
        s = x.get("step")
        if not s or x.get("actor") == "history":
            continue
        try:
            ts = time.mktime(time.strptime(x["ts"][:19], "%Y-%m-%dT%H:%M:%S"))
        except Exception:
            continue
        if x.get("action") in ACTIVE | DONE:
            last[s] = (ts, x.get("action"))
    return {s for s, (ts, a) in last.items() if a in ACTIVE and ts > cutoff}


def prs(step, include_closed=False):
    return ledger.proof_prs(step, include_closed=include_closed)


def desk(step):
    try:
        p = subprocess.run(["curl", "-fsS", "--max-time", "15", f"https://pequalnp.com/desk/step?gap={step}"],
                           capture_output=True, text=True)
        d = json.loads(p.stdout)
        return (d.get("state"), d.get("reason")) if p.returncode == 0 else (None, None)
    except (AttributeError, OSError, ValueError, subprocess.SubprocessError):
        return None, None


def pause_left():
    try:
        with DESK_PAUSE.open() as f:
            fcntl.flock(f, fcntl.LOCK_SH)
            return max(0, math.ceil(float(f.read()) - time.time()))
    except FileNotFoundError:
        return 0


def pause_until(timestamp):
    with DESK_PAUSE.open("a+") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        f.seek(0)
        previous = float(f.read() or 0)
        if timestamp > previous:
            f.seek(0)
            f.truncate()
            f.write(str(timestamp))
            f.flush()


def note_desk_pause(output):
    """The native client prints the desk's ISO timestamp on an account pause."""
    match = re.search(r"paused until (\d{4}-\d\d-\d\dT[\d:.]+Z)", output)
    if match:
        pause_until(datetime.fromisoformat(match[1].replace("Z", "+00:00")).timestamp())


def renew_before_pr(lease, update=None):
    """Return a reason to stop unless the desk confirms this exact lease is live."""
    if not isinstance(lease, str) or not re.fullmatch(r"[0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}", lease):
        return "missing or invalid lease"
    req = Request("https://pequalnp.com/desk/beat?" + urlencode({"lease": lease}), method="POST")
    try:
        with urlopen(req, timeout=12) as response:
            receipt = json.load(response)
        renewed = receipt["lease"]
        expires = datetime.fromisoformat(renewed["expires_at"].replace("Z", "+00:00"))
        if renewed["id"] != lease or expires <= datetime.now(timezone.utc):
            return "desk did not renew this lease"
        if update is not None:
            update(renewed["expires_at"])
    except HTTPError as exc:
        if exc.code == 429:
            try:
                body = json.load(exc)
                note_desk_pause(str(body.get("error", "")))
                interval = max(1, int(body.get("retry_after_s", 60)))
            except (AttributeError, OSError, ValueError, TypeError):
                interval = 60
            pause_until(time.time() + interval)
        return f"lease renewal HTTP {exc.code}"
    except (URLError, OSError, ValueError, KeyError, TypeError, AttributeError):
        return "lease renewal unavailable"
    return None


def before_pr(step, lease, update=None):
    """Check the public record and renew the assignment immediately before publication."""
    if pause_left():
        return "desk submissions paused"
    pulls = prs(step, include_closed=True)
    if pulls is None:
        return "GitHub pull request lookup unavailable"
    for pull in pulls:
        author = (pull.get("author") or {}).get("login", "")
        if pull["state"] in ("OPEN", "MERGED") or author.casefold() == ME.casefold():
            return f"existing {pull['state']} PR #{pull.get('number')}"
    state, reason = desk(step)
    if state not in ("leased", "open") or reason == "resting_after_submit":
        return "desk status " + str(reason or state or "unavailable")
    return renew_before_pr(lease) if update is None else renew_before_pr(lease, update)


def before_worktree_pr(wt, step):
    path = Path(wt) / ".pnp" / (step + ".json")
    try:
        assignment = json.loads(path.read_bytes())
        if assignment["gap"]["id"] != step:
            return "desk receipt names a different unit"
        lease = assignment["lease"]["id"]
    except (OSError, ValueError, KeyError, TypeError):
        return "desk receipt unavailable"
    def sync_expiry(stamp):
        current = json.loads(path.read_bytes())
        if current["gap"]["id"] != step or current["lease"]["id"] != lease:
            raise ValueError("the worktree now holds a different assignment")
        current["lease"]["expires_at"] = stamp
        with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as tmp:
            json.dump(current, tmp)
        os.replace(tmp.name, path)

    return before_pr(step, lease, sync_expiry)


@contextmanager
def publication(step):
    """Serialize all local paths to an upstream PR and keep its receipt across restarts."""
    if not re.fullmatch(r"L-[a-z]+-\d+", step):
        yield None
        return
    PUBLICATIONS.mkdir(exist_ok=True)
    with (PUBLICATIONS / step).open("a+") as receipt:
        try:
            fcntl.flock(receipt, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            yield None
            return
        receipt.seek(0)
        if receipt.read().strip():
            yield None
            return
        yield receipt


def remember_pr(receipt, rc, output):
    match = re.search(r"https://github\.com/open-goat/pequalnp-proofs/pull/\d+\b", output)
    if rc == 0 and match:
        receipt.write(match.group() + "\n")
        receipt.flush()
        os.fsync(receipt.fileno())
        return match.group()
    return None


def submit_from_worktree(wt, step, send):
    with publication(step) as receipt:
        if receipt is None:
            return 75, "another worker already owns or published this pull request"
        reason = before_worktree_pr(wt, step)
        if reason:
            return 75, reason
        rc, out = send()
        remember_pr(receipt, rc, out)
        return rc, out


@contextmanager
def race_records_lock():
    directory = Path(RACED)
    directory.mkdir(exist_ok=True)
    with (directory / ".records.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def retract_closed_race(step, marker, pulls, desk_status):
    match = re.fullmatch(r"PR #(\d+) by \S+ \(OPEN\)", marker)
    if not match or not pulls or desk_status != ("open", None):
        return False
    if any(p["state"] != "CLOSED" or p["author"]["login"].casefold() == ME.casefold() for p in pulls):
        return False
    if not any(p["number"] == int(match[1]) for p in pulls):
        return False
    path = Path(RACED) / step
    with race_records_lock():
        if not path.exists() or path.read_text().strip() != marker:
            return False
        records = [r for r in ledger.rows() if r.get("step") == step]
        losses = [r for r in records if r.get("actor") == "racemon" and r.get("action") == "lost"
                  and r.get("reason") == "raced: " + marker]
        if not losses:
            return False
        retracted = {(r.get("evidence") or {}).get("prior_ts") for r in records if r.get("action") == "race_retracted"}
        for loss in losses:
            if loss["ts"] not in retracted:
                ledger.append({"step": step, "actor": "racemon", "action": "race_retracted",
                               "reason": "Competing PR closed unmerged and the desk reopened the unit.",
                               "evidence": {"prior_ts": loss["ts"], "prior_marker": marker, "pr": int(match[1])}})
        path.unlink()
    return True


def revisit_reopened():
    directory = Path(RACED)
    if not directory.is_dir():
        return
    offered = ledger.gaps()
    candidates = []
    for path in directory.iterdir():
        row = offered.get(path.name, {})
        if row.get("offerable_now") is not True or row.get("held_now") or row.get("pr_open"):
            continue
        try:
            marker = path.read_text().strip()
        except FileNotFoundError:
            continue
        if marker.startswith("PR #") and marker.endswith(" (OPEN)"):
            candidates.append((path.name, marker))
    if not candidates:
        return
    candidates.sort()
    # Rotate through older opportunities without delaying the live lease monitor.
    limit = 3
    start = (int(time.time()) // CYCLE * limit) % len(candidates)
    for i in range(min(limit, len(candidates))):
        step, marker = candidates[(start + i) % len(candidates)]
        status = desk(step)
        if status == ("open", None):
            retract_closed_race(step, marker, prs(step, include_closed=True), status)


def drop(step, why, co):
    with race_records_lock():
        (Path(RACED) / step).write_text(why + "\n")
        ledger.append({"step": step, "actor": "racemon", "action": "lost", "verdict": "lost", "reason": "raced: " + why})
    rel = None
    if co:
        r = subprocess.run(["tools/pnp.sh", "release", step, "other"], cwd=co, capture_output=True, text=True, timeout=60)
        rel = (r.returncode, (r.stdout + r.stderr)[-200:])
        subprocess.run(["pkill", "-f", f"pnp.sh beat {step}$"], capture_output=True)
        subprocess.run(["pkill", "-f", f"pnp.sh beat {step} "], capture_output=True)
    log(event="dropped", step=step, why=why, checkout=co, release=rel)


def cycle():
    leases = live_leases()
    steps = set(leases) | ledger_active()
    for s in sorted(steps):
        if os.path.exists(os.path.join(RACED, s)):
            continue
        L = prs(s)
        time.sleep(1)
        if L is None:
            continue
        mine = [x for x in L if x["author"]["login"] == ME]
        if mine:
            continue  # we already submitted: nothing to drop
        others = [x for x in L if x["author"]["login"] != ME]
        if others:
            drop(s, f"PR #{others[0]['number']} by {others[0]['author']['login']} ({others[0]['state']})", leases.get(s))
            continue
        st, reason = desk(s)
        time.sleep(3)
        if st in RACED_STATES or reason in RACED_STATES:
            drop(s, f"desk state {st} {reason or ''}".strip(), leases.get(s))
    log(event="cycle", watched=sorted(steps), leases=sorted(leases))
    revisit_reopened()


if __name__ == "__main__":
    once = "--once" in sys.argv
    while not os.path.exists(STOP):
        try:
            cycle()
        except Exception as e:
            log(event="error", err=repr(e)[:300])
        if once:
            break
        for _ in range(CYCLE // 5):
            if os.path.exists(STOP):
                break
            time.sleep(5)
