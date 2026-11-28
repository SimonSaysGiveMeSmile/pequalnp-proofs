"""Watch the two-lit family ('The two-lit function of the graph H on n points with mask M ...') and submit each
SAT row at once. The shared promise submitter runs the exact proposition checker on GitHub Actions
and publishes the verified circuit under its live assignment.

    nohup python3 twolit_hunt.py --wt wt1 --watch &      Log: factory/twolit_hunt.log   Stop: touch factory/STOP
"""
import json, os, sys, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
PIPE = os.path.dirname(HERE); ROOT = os.path.dirname(PIPE)
sys.path.insert(0, HERE); sys.path.insert(0, PIPE)
import re, calendar
import ledger, twolit, promise_hunt as ph
WIT = os.path.join(HERE, "twolit_witness.json")  # gid -> [gates, out, retry_epoch] for head-start refusals


def retry_at(why):
    m = re.search(r"back after (\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d)", why)
    return calendar.timegm(time.strptime(m.group(1), "%Y-%m-%dT%H:%M:%S")) + 30 if m else None
ph.LOG = LOG = os.path.join(HERE, "twolit_hunt.log")
SEEN = os.path.join(HERE, "twolit_seen.json")
STOP = ph.STOP
FAM = "two-lit function of the graph"
_fast = ph.fast_submit


def fast_submit(wt, gid, r, gates, out):
    """wt1 is ours alone: drop stray untracked proof files first (a PR must add exactly one file)."""
    ph.sh("git clean -fdq lean/PEqualNP/Outside", wt, 60)
    try:
        return _fast(wt, gid, r, gates, out)
    finally:
        ph.sh("git clean -fdq lean/PEqualNP/Outside", wt, 60)


def watch(wt, interval=20, workers=4, timeout=60, per_cycle=8):
    from concurrent.futures import ThreadPoolExecutor, as_completed
    seen = json.load(open(SEEN)) if os.path.exists(SEEN) else {}
    lock = threading.Lock()
    while not os.path.exists(STOP):
        try:
            if os.path.exists(ledger.GAPS):
                os.utime(ledger.GAPS, (0, 0))
            g = ledger.gaps()
            wit = json.load(open(WIT)) if os.path.exists(WIT) else {}
            for gid, (gs, out, at) in list(wit.items()):
                if time.time() < at:
                    continue
                del wit[gid]
                if gid in g:
                    with lock:
                        pr, why = fast_submit(wt, gid, g[gid], gs, out)
                    seen[gid] = pr or why[:120]
                    ph.log(id=gid, event="watch_submit", retry=True, pr=pr, why=why)
                    at2 = None if pr else retry_at(why)
                    if at2:
                        wit[gid] = [gs, out, at2]
            json.dump(wit, open(WIT, "w"))
            todo = []
            for gid, r in sorted(g.items(), key=lambda kv: -int(kv[0].rsplit("-", 1)[-1]) if kv[0].rsplit("-", 1)[-1].isdigit() else 0):
                if gid in seen or FAM not in (r.get("title") or ""):
                    continue
                if r.get("pr_numbers") or int(r.get("pr_open") or 0):
                    seen[gid] = "pr_listed"; continue
                try:
                    n, m, k = twolit.parse(r)
                    todo.append((gid, r, n, m, k))
                except Exception:
                    seen[gid] = "unparsed"
            # Newest rows first and only a few per cycle, so the feed is re-polled every minute or two
            # (an uncapped batch of 150 rows blocked for 18 min and lost every race by ~10 min).
            todo = todo[:per_cycle]
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futs = {ex.submit(twolit.synth, m, k, n, timeout, twolit.is_mono(r)): (gid, r, k) for gid, r, n, m, k in todo}
                for f in as_completed(futs):
                    gid, r, k = futs[f]
                    try:
                        res = f.result()
                    except Exception as e:
                        ph.log(event="watch_error", id=gid, err=repr(e)[:300]); seen[gid] = "error"; continue
                    if res == "UNSAT":
                        seen[gid] = "unsat"
                        ledger.append({"step": gid, "actor": "twolit-watch", "action": "note", "verdict": "refuted_by_sat",
                                       "reason": f"kissat UNSAT at <= {k} gates on the two-lit inputs"})
                    elif res is None:
                        seen[gid] = "timeout"
                    else:
                        with lock:
                            pr, why = fast_submit(wt, gid, r, *res)
                        seen[gid] = pr or why[:120]
                        ph.log(id=gid, event="watch_submit", pr=pr, why=why)
                        at = None if pr else retry_at(why)
                        if at:
                            w2 = json.load(open(WIT)) if os.path.exists(WIT) else {}
                            w2[gid] = [res[0], res[1], at]; json.dump(w2, open(WIT, "w"))
                    json.dump(seen, open(SEEN, "w"))
            json.dump(seen, open(SEEN, "w"))
            ph.log(event="watch_cycle", family=sum(1 for r in g.values() if FAM in (r.get("title") or "")), solved=len(todo))
        except Exception as e:
            ph.log(event="watch_error", err=repr(e)[:300])
        for _ in range(interval // 5):
            if os.path.exists(STOP):
                break
            time.sleep(5)


if __name__ == "__main__":
    a = sys.argv[1:]
    watch(os.path.join(ROOT, a[a.index("--wt") + 1]))
