"""Race monitor: drop our work on any step that someone else has already submitted.

Every CYCLE seconds:
  active steps = (a) live leases in any worktree's .pnp/<ID>.json (expires_at in the future), plus
                 (b) ledger rows by our actors in the last 3 h whose latest action is triaged/leased/built/checked.
  For each active step: GitHub PR by ANOTHER author (open or merged) whose title names the step, or desk state
  not_open / pr_open / resting_after_submit  ->  RACED.
  On RACED: ledger record (action lost, verdict lost) so every gate refuses it; write pipeline/raced/<ID>;
            if we hold a live lease: tools/pnp.sh release <ID> other from that worktree, and stop its
            heartbeat (pkill -f on the exact 'beat <ID>' command only).
Never touches a step for which WE already have a PR.  Stop: touch pipeline/RACEMON_STOP.  Log: pipeline/racemon.log
"""
import glob, json, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import ledger

ME = "SimonSaysGiveMeSmile"
CYCLE = 120
STOP = os.path.join(HERE, "RACEMON_STOP")
LOG = os.path.join(HERE, "racemon.log")
RACED = os.path.join(HERE, "raced")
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


def prs(step):
    p = subprocess.run(["gh", "pr", "list", "--repo", "open-goat/pequalnp-proofs", "--state", "all", "--search",
                        f"{step} in:title", "--json", "number,state,title,author", "--limit", "20"],
                       capture_output=True, text=True, timeout=60)
    try:
        L = json.loads(p.stdout or "[]")
    except Exception:
        return None
    pat = re.compile(re.escape(step) + r"(?!\d)")
    return [x for x in L if pat.search(x["title"]) and x["state"] in ("OPEN", "MERGED")]


def desk(step):
    p = subprocess.run(["curl", "-s", "--max-time", "15", f"https://pequalnp.com/desk/step?gap={step}"],
                       capture_output=True, text=True)
    try:
        d = json.loads(p.stdout)
        return d.get("state"), d.get("reason")
    except Exception:
        return None, None


def drop(step, why, co):
    os.makedirs(RACED, exist_ok=True)
    open(os.path.join(RACED, step), "w").write(why + "\n")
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
