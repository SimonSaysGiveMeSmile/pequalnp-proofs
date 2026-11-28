"""Hunt the hard one-a-side promise rows (bar one below the AND/OR cost) with long SAT runs; on a witness,
build, guard, check-lean, gate --have-proof, lease --proof-of, check (with heartbeat), submit at once.

    nohup python3 promise_hunt.py --wt wt3 --timeout 3600 L-meta-19043 ... &
Log: factory/promise_hunt.log   Stop: touch factory/STOP
"""
import json, os, re, subprocess, sys, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
PIPE = os.path.dirname(HERE)
ROOT = os.path.dirname(PIPE)
sys.path.insert(0, HERE); sys.path.insert(0, PIPE)
import promise, ledger, racemon
LOG = os.path.join(HERE, "promise_hunt.log")
STOP = os.path.join(HERE, "STOP")
SCR = "/tmp/promise-hunt"


def log(**kw):
    kw["t"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    with open(LOG, "a") as f:
        f.write(json.dumps(kw) + "\n")


def sh(cmd, cwd, timeout=600):
    try:
        r = subprocess.run(cmd, shell=True, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired as e:
        return 124, str(e)


def parse(r):
    m = re.search(r"(\d+) by (\d+) (?:bipartite )?graph with mask (\d+).*at most (\d+) gates", r["title"])
    return tuple(int(x) for x in m.groups())


def build_check(wt, gid, r, gates, out):
    path = os.path.join(wt, r["file"])
    imps = r.get("imports") or ["PEqualNP.Defs"]
    text = promise.lean_proof(gid, r["statement"], gates, out, imports=imps)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w").write(text)
    stmt = os.path.join(SCR, f"stmt_{gid}.txt")
    os.makedirs(SCR, exist_ok=True)
    open(stmt, "w").write(r["statement"])
    rc, o = sh(f"node {PIPE}/guard.mjs {wt} {path} {','.join(imps)}", wt, 60)
    if rc:
        return False, "guard: " + o[-300:]
    rc, o = sh(f"nice -n 10 node tools/check-lean.mjs {r['file']} {stmt} check", wt, 1800)
    return ("ACCEPTED" in o and rc == 0), o[-400:]


def submit(wt, gid):
    if os.path.exists(STOP) or racemon.pause_left():
        return None, "desk submissions paused"
    ok, why = ledger.gate(gid, "promise-hunt", have_proof=True)
    if not ok:
        return None, "gate: " + why
    rc, o = sh(f"tools/pnp.sh next --proof-of {gid}", wt, 120)
    racemon.note_desk_pause(o)
    if rc or "LEASE" not in o:
        return None, "lease: " + o[-300:]
    ledger.append({"step": gid, "actor": "promise-hunt", "action": "leased"})
    stop = threading.Event()

    def beat():
        while not stop.wait(240):
            sh(f"tools/pnp.sh beat {gid}", wt, 60)
    threading.Thread(target=beat, daemon=True).start()
    try:
        rc, o = sh(f"nice -n 10 tools/pnp.sh check {gid}", wt, 1700)
    finally:
        stop.set()
    if rc:
        sh(f"tools/pnp.sh release {gid} other", wt)
        return None, "check: " + o[-300:]
    reason = racemon.before_worktree_pr(wt, gid)
    if reason:
        sh(f"tools/pnp.sh release {gid} other", wt, 60)
        return None, "withheld before submit: " + reason
    rc, o = sh(f"tools/pnp.sh submit {gid}", wt, 300)
    m = re.search(r"https://github.com/open-goat/pequalnp-proofs/pull/\d+", o)
    if rc or not m:
        return None, "submit: " + o[-300:]
    ledger.append({"step": gid, "actor": "promise-hunt", "action": "submitted", "verdict": "submitted",
                   "evidence": {"pr": m.group(0)}})
    return m.group(0), "ok"


SEEN = os.path.join(HERE, "promise_seen.json")
TEMPLATE_OK = os.path.join(HERE, "promise_template_ok")  # written once check-lean ACCEPTED a file of this template


def is_mono(r):
    return "AND/OR/NOT" not in r["title"]  # monotone RepSizeAtMost rows: no NOT gates


def fast_submit(wt, gid, r, gates, out):
    """Watch mode: speed decides races. Guard + pnp check (lake build) only; check-lean once the template is proven."""
    sh("git fetch -q upstream main && git checkout -q --detach upstream/main", wt, 300)
    import racemon
    L = racemon.prs(gid)
    if L is None or L:  # any PR, ours included: never race others, never duplicate our own
        return None, f"raced before submit: {[(x['number'], x['author']['login']) for x in (L or [])]}"
    tok = TEMPLATE_OK + (".mono" if is_mono(r) else "")
    if not os.path.exists(tok):
        ok, o = build_check(wt, gid, r, gates, out)
        if not ok:
            return None, "check-lean: " + o[-300:]
        open(tok, "w").write(gid + "\n")
    else:
        path = os.path.join(wt, r["file"])
        imps = r.get("imports") or ["PEqualNP.Defs"]
        os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w").write(promise.lean_proof(gid, r["statement"], gates, out, imports=imps))
        rc, o = sh(f"node {PIPE}/guard.mjs {wt} {path} {','.join(imps)}", wt, 60)
        if rc:
            os.remove(path)
            return None, "guard: " + o[-300:]
    pr, why = submit(wt, gid)
    sh("git checkout -q --detach upstream/main", wt, 120)
    return pr, why


def watch(wt, interval=60, workers=4):
    """Solve fresh rows in parallel (kissat per thread); one submitter, each row the moment it is SAT."""
    from concurrent.futures import ThreadPoolExecutor, as_completed
    seen = json.load(open(SEEN)) if os.path.exists(SEEN) else {}
    sub_lock = threading.Lock()
    while not os.path.exists(STOP):
        try:
            if os.path.exists(ledger.GAPS):
                os.utime(ledger.GAPS, (0, 0))  # force a fresh gaps.json
            g = ledger.gaps()
            todo = []
            for gid, r in sorted(g.items(), key=lambda kv: -int(kv[0].rsplit("-", 1)[-1]) if kv[0].rsplit("-", 1)[-1].isdigit() else 0):
                if gid in seen or "one-a-side promise" not in (r.get("title") or "").lower():
                    continue
                if r.get("pr_numbers") or int(r.get("pr_open") or 0):
                    seen[gid] = "pr_listed"; continue
                try:
                    pr_ = parse(r)
                    if pr_[3] == 0:
                        seen[gid] = "k0"; continue
                    todo.append((gid, r, pr_))
                except Exception:
                    seen[gid] = "unparsed"
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futs = {ex.submit(promise.synth, mask, k, n, m, 45, is_mono(r)): (gid, r, k) for gid, r, (n, m, mask, k) in todo}
                for f in as_completed(futs):
                    gid, r, k = futs[f]
                    try:
                        res = f.result()
                    except Exception as e:
                        log(event="watch_error", id=gid, err=repr(e)[:300]); continue
                    if res == "UNSAT":
                        seen[gid] = "unsat"
                        ledger.append({"step": gid, "actor": "promise-watch", "action": "note", "verdict": "refuted_by_sat",
                                       "reason": f"kissat UNSAT at <= {k} gates on the promise"})
                    elif res is None:
                        seen[gid] = "timeout"  # hard row: left to promise_hunt with long timeouts
                    else:
                        with sub_lock:
                            pr, why = fast_submit(wt, gid, r, *res)
                        seen[gid] = pr or why[:120]
                        log(id=gid, event="watch_submit", pr=pr, why=why)
                    json.dump(seen, open(SEEN, "w"))
            json.dump(seen, open(SEEN, "w"))
            log(event="watch_cycle", family=sum(1 for r in g.values() if "one-a-side promise" in (r.get("title") or "")),
                solved=len(todo))
        except Exception as e:
            log(event="watch_error", err=repr(e)[:300])
        for _ in range(interval // 5):
            if os.path.exists(STOP):
                break
            time.sleep(5)


def main():
    a = sys.argv[1:]
    wt = os.path.join(ROOT, a[a.index("--wt") + 1])
    if "--watch" in a:
        return watch(wt)
    T = int(a[a.index("--timeout") + 1]) if "--timeout" in a else 1800
    ids = [x for x in a if x.startswith("L-")]
    g = ledger.gaps()
    for gid in ids:
        if os.path.exists(STOP):
            break
        r = g.get(gid)
        if not r:
            continue
        n, m, mask, k = parse(r)
        t0 = time.time()
        res = promise.synth(mask, k, n, m, timeout=T, mono=is_mono(r))
        log(id=gid, k=k, result="UNSAT" if res == "UNSAT" else ("timeout" if res is None else "SAT"), secs=round(time.time() - t0))
        if res == "UNSAT":
            ledger.append({"step": gid, "actor": "promise-hunt", "action": "note", "verdict": "refuted_by_sat",
                           "reason": f"kissat UNSAT: no AND/OR/NOT fan-in-2 circuit with <= {k} gates on the promise"})
            continue
        if res is None:
            continue
        gates, out = res
        json.dump({"id": gid, "gates": gates, "out": out}, open(os.path.join(HERE, f"promise_{gid}.json"), "w"))
        sh("git fetch -q upstream main && git checkout -q --detach upstream/main", wt, 300)
        ok, o = build_check(wt, gid, r, gates, out)
        log(id=gid, event="checked", ok=ok, out=o[-200:])
        if not ok:
            continue
        pr, why = submit(wt, gid)
        log(id=gid, event="submit", pr=pr, why=why)
        sh("git checkout -q --detach upstream/main", wt, 120)


if __name__ == "__main__":
    main()
