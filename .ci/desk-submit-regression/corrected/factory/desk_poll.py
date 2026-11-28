"""Desk poller: take steps FROM THE DESK as soon as they are free (join.txt: take the step before proving it),
and solve the shapes we have solvers for at once.

Every INTERVAL s it asks `tools/pnp.sh next --level L` for L in LEVELS in its own worktree. If no step is free,
the desk leases nothing. If it hands us a step:
  * one-a-side promise row -> promise.synth -> Lean file -> guard -> pnp check (with heartbeat) -> submit
  * anything else -> hand it back at once with reason other (it is not offered to us again for an hour)
    and count it. After MAX_RELEASES_PER_HOUR hand-backs the poller pauses until the hour is over.
Log: factory/desk_poll.log   Stop: touch factory/STOP
"""
import json, os, re, subprocess, sys, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
PIPE = os.path.dirname(HERE)
ROOT = os.path.dirname(PIPE)
sys.path.insert(0, HERE); sys.path.insert(0, PIPE)
import promise, twolit, ledger, racer, racemon, hosted_check, promise_hunt as ph
LOG = os.path.join(HERE, "desk_poll.log")
STOP = os.path.join(HERE, "STOP")
INTERVAL = 8
SYNTH_T = 240
LEVELS = ["", "--level solid", "--level warmup"]
MAX_RELEASES_PER_HOUR = 40


def log(**kw):
    kw["t"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    with open(LOG, "a") as f:
        f.write(json.dumps(kw) + "\n")


TABLE = (r"\(fun (?:\(u : Fin (?P<n>\d+)\) \(v : Fin (?P<m>\d+)\)|u v : Fin (?P<square>\d+))"
         r" => \((?P<mask>\d+) : ℕ\)\.testBit \((?P<stride>\d+) \* u\.val \+ v\.val\)\)")
STMT_RE = [
    (re.compile(r"PEqualNP\.Represents\.RepSizeAtMost " + TABLE + r" (?P<k>\d+)"), True),
    (re.compile(r"∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C "
                r"∧ C\.size ≤ (?P<k>\d+) ∧ PEqualNP\.Represents\.Represents " + TABLE + r" C"), False),
]


def parse_stmt(st):
    """-> (n, m, mask, k, mono) for the two promise statement forms we can prove, else None."""
    st = " ".join((st or "").split())
    for rx, mono in STMT_RE:
        match = rx.fullmatch(st)
        if not match:
            continue
        n = int(match["n"] or match["square"])
        m = int(match["m"] or match["square"])
        if int(match["stride"]) != m:
            return None
        return n, m, int(match["mask"]), int(match["k"]), mono
    return None


def clean(wt):
    """Leased steps leave skeleton files; submit needs exactly one added file."""
    ph.sh("git checkout -q -- . && git clean -fdq lean/PEqualNP/Outside", wt, 60)


TWOLIT_RE = re.compile(r"^∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.(FanInTwo|Monotone2) C ∧ C\.size ≤ (\d+) ∧ ∀ i j : Fin (\d+), C\.eval \(List\.ofFn fun k : Fin (\d+) => decide \(k = i ∨ k = j\)\) = \((\d+) : ℕ\)\.testBit \((\d+) \* min i\.val j\.val \+ max i\.val j\.val\)$")


def solver_for(g):
    """-> zero-arg callable returning (gates, out) | 'UNSAT' | None, or None if we have no solver."""
    st = " ".join((g.get("statement") or "").split())
    p = parse_stmt(st)
    if p:
        n, mm, mask, k, mono = p
        return lambda: promise.synth(mask, k, n, mm, timeout=SYNTH_T, mono=mono)
    t = TWOLIT_RE.match(st)
    if t:
        pred, k, n, n2, mask, mul = t.groups()
        k, n, mask = int(k), int(n), int(mask)
        if int(n2) == n and int(mul) == n:
            mono = pred == "Monotone2"

            def run():
                try:  # Codex's checked circuit bank (pequalnp-proofs-codex/.pnp/twolit6/lookup.py); a miss is inconclusive
                    sys.path.insert(0, os.path.join(ROOT, "pequalnp-proofs-codex", ".pnp", "twolit6"))
                    import lookup
                    hit = lookup.lookup(mask, k, n, mono)
                    if hit:
                        return hit
                except Exception as e:
                    log(event="lookup_error", err=repr(e)[:200])
                return twolit.synth(mask, k, n, timeout=SYNTH_T, mono=mono)
            return run
    return None


def solve_promise(wt, gid, g):
    f = solver_for(g)
    if not f:
        return None
    res = f()
    if not isinstance(res, tuple):
        return "unsat" if res == "UNSAT" else "timeout"
    gates, out = res
    imps = g.get("imports") or ["PEqualNP.Defs"]
    return check_submit(wt, gid, g, promise.lean_proof(gid, g["statement"], gates, out, imports=imps))


def beating(wt, gid):
    stop = threading.Event()

    def beat():
        while not stop.wait(240):
            if os.path.exists(STOP) or racemon.pause_left():
                return
            rc, detail = ph.sh(f"tools/pnp.sh beat {gid}", wt, 60)
            racemon.note_desk_pause(detail)
            if rc in (3, 120):
                return
    threading.Thread(target=beat, daemon=True).start()
    return stop


def check_submit(wt, gid, g, text):
    clean(wt)
    open(os.path.join(wt, g["file"]), "w").write(text)
    stop = beating(wt, gid)
    try:
        rc, o = hosted_check.assigned(wt, gid)
    finally:
        stop.set()
    if rc:
        return "check_failed: " + o[-200:]
    rc, o = racemon.submit_from_worktree(wt, gid, lambda: ph.sh(f"tools/pnp.sh submit {gid}", wt, 300))
    pr = re.search(r"https://github.com/open-goat/pequalnp-proofs/pull/\d+", o)
    if rc == 0 and pr:
        ledger.append({"step": gid, "actor": "desk-poll", "action": "submitted", "verdict": "submitted",
                       "evidence": {"pr": pr.group(0)}})
        return "submitted " + pr.group(0)
    return "submit_failed: " + o[-200:]


def raceable(g):
    t, st = (g.get("title") or ""), (g.get("statement") or "").lstrip()
    return not (t.startswith("False") or st.startswith("¬"))


def solve_race(wt, gid, g):
    import racemon
    stop = beating(wt, gid)
    try:
        text = racer.race(wt, gid, g, log=lambda **kw: log(**kw))
    finally:
        stop.set()
    if not text:
        return "race_lost"
    L = racemon.prs(gid)
    if L:
        return f"raced during race: {[(x['number'], x['author']['login']) for x in L]}"
    return check_submit(wt, gid, g, text)


def work(wt, gid, g, lvl, releases, pool):
    try:
        r = solve_promise(wt, gid, g) if g else None
        if g and r in (None, "timeout") and raceable(g):
            r = solve_race(wt, gid, g)
        log(id=gid, level=lvl, wt=os.path.basename(wt), title=(g.get("title") or "")[:120], result=r)
        if not (r or "").startswith("submitted"):
            why = "statement_seems_false" if r == "unsat" else "other"
            ph.sh(f"tools/pnp.sh release {gid} {why}", wt, 60)
            ledger.append({"step": gid, "actor": "desk-poll", "action": "released", "reason": f"{why}: {r}"})
            releases.append(time.time())
    except Exception as e:
        log(id=gid, event="error", err=repr(e)[:300])
    finally:
        clean(wt)
        pool.append(wt)


def main():
    a = sys.argv[1:]
    pool = [os.path.join(ROOT, w) for w in a[a.index("--wt") + 1].split(",")]
    releases = []
    li = 0
    last_fetch = 0
    while not os.path.exists(STOP):
        left = racemon.pause_left()
        if left:
            time.sleep(min(left, 30))
            continue
        releases[:] = [t for t in releases if time.time() - t < 3600]
        if pool and len(releases) < MAX_RELEASES_PER_HOUR:
            wt = pool.pop()
            clean(wt)
            if time.time() - last_fetch > 120:
                ph.sh("git fetch -q upstream main", wt, 120); last_fetch = time.time()
            ph.sh("git checkout -q --detach upstream/main", wt, 120)
            lvl = LEVELS[li % len(LEVELS)]; li += 1
            rc, o = ph.sh(f"tools/pnp.sh next --another {lvl}", wt, 120)
            racemon.note_desk_pause(o)
            gid = ledger.leased_unit(rc, o)
            if not gid:
                pool.append(wt)
            else:
                try:
                    with open(os.path.join(wt, ".pnp", f"{gid}.json"), encoding="utf-8") as f:
                        assignment = json.load(f)
                except (OSError, ValueError):
                    assignment = {}
                g = assignment.get("gap") or {}
                if g.get("id") != gid or ledger.returned_lease(wt, gid, assignment):
                    pool.append(wt)
                else:
                    ledger.append({"step": gid, "actor": "desk-poll", "action": "leased"})
                    threading.Thread(target=work, args=(wt, gid, g, lvl, releases, pool), daemon=True).start()
        time.sleep(INTERVAL)


if __name__ == "__main__":
    main()
