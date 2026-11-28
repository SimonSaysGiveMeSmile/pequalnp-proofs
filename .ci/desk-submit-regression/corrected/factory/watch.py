"""Ladder factory watcher: the always-on loop that turns stored circuits (best.json) into pull requests.

    python3 watch.py [--once] [--dry] [--interval 60] [--best PATH] [--max-rows 6] [--select]
        --once      one cycle, then exit
        --dry       emit, build, guard, then delete the file (no gate, so no 'triaged' claim; no lease, no desk)
        --select    print the certifiable rows in order and exit (no gate, no build, no desk)
        --best      best-circuit store (default factory/best.json, or env FACTORY_BEST)
        --no-refresh  do not touch gaps.json
    Stop: touch factory/STOP (checked between rows and every 5 s while sleeping).

Each cycle
  1. head.json (small) is fetched; gaps.json is re-downloaded only when its version changed
     (and at most every --min-refresh s); otherwise gaps.json is touched so ledger.gaps() does not re-download it.
  2. targets.load_targets() + best.json.
  3. certifiable = bound >= size of our verified circuit for the row's fkey, row file not on upstream/main,
     not backed off. Order: weight desc, then bound asc.
  4. up to 2 rows in parallel, worktrees wt6 / wt7: reset to upstream main -> ledger gate (--have-proof --actor
     factory) -> emit(target, circuit) -> write file -> nice'd lake build (25 min) -> guard.mjs -> [dry: stop]
     -> gate again + limits -> pnp next --proof-of -> heartbeat thread -> pnp check -> pnp submit -> gh pr comment
     (credit) -> reset. Every outcome goes to ledger.jsonl (actor factory) and factory/watch.log.jsonl.
Every exit after the lease releases or submits it (also on an exception); pnp.sh exit 120 (STOPPED) or SIGTERM halts:
no new lease, the leased row is finished or handed back. Right before submit the open PRs are searched again.
Desk limits kept: <=5 held steps for the handle (counted from the ledger), <=2 releases/hour from this loop
(no new lease while the quota is used up), >=3 s between desk calls (one lock for every desk-touching command).

Kinds besides dnf/negdnf/count:
  expr   any HasCircuitSize EXPR row with n <= 14 (targets.py kind "expr", emit.py sound_tab). Its truth table comes
         from the Lean cache tt_cache.json; each cycle at most LEANEVAL_PER_CYCLE uncached rows (not on main, no PR,
         not backed off) are evaluated with leaneval (one Lean run each, LEANEVAL_TIMEOUT s); a failure is not retried
         for LEANEVAL_RETRY s. Never in --select.
  value  desk rows "kind": "value" (value.py: least k, k-gate witness + LRAT certificate of enc2 at k-1). A row with no
         V_<id>__k*.lean on upstream/main and no solution yet gets ONE background job at a time:
         `value.py solve <id> --check wt4` (wt4 reset to upstream main, locks/wt4.lock, VALUE_TIMEOUT s), whose file
         and summary go to factory/value_out/<id>.lean|json. A solved row then runs the same path as a ladder row
         (build, guard, gate, next --proof-of) plus, after the lease: the desk's gap must be that value step (template,
         file_form, value_max >= k), `tools/pnp.sh value <id> <k>` must record exactly our V file/module and leave our
         bytes untouched, and right before submit no V file of the row may have reached main.
  notgate  rows with a NOT on a gate and no dead gate (targets.py kind "notgate", loaded with notgate=True).
         Certifiable when notgate.witness(target, best circuit of the row's fkey) gives a circuit that passes
         notgate.check_row with <= k gates (searched only when the swept start circuit has <= k + NOTGATE_SLACK
         gates; cached per row, k and circuit). That witness, not the best circuit, goes to emit.py (whose
         emit_notgate then uses it as is), the build and the backoff size; the rest of the path is unchanged.
         The credit comment names the engine, our NOT lemmas, the construction used and whether the NOT can be
         deleted (notgate.deletable).
Heavy work of this process (pre-lease lake builds, leaneval, the value job) shares HEAVY=2 slots; the post-lease
`pnp check` is not held back by them.
"""
import fcntl, hashlib, json, os, re, signal, subprocess, sys, threading, time, queue

HERE = os.path.dirname(os.path.abspath(__file__))
PIPE = os.path.dirname(HERE)
ROOT = os.path.dirname(PIPE)
REPO = os.path.join(ROOT, "pequalnp-proofs")
sys.path.insert(0, HERE)
sys.path.insert(1, PIPE)
import targets  # noqa: E402
import ledger  # noqa: E402
import racemon  # noqa: E402
import value as valuemod  # noqa: E402
from run import reset  # noqa: E402  (reused: worktree reset to upstream main)

ACTOR = "factory"
GAPS = targets.GAPS
GAPS_URL = "https://data.pequalnp.com/data/desk/gaps.json"
HEAD_URL = "https://data.pequalnp.com/head.json"
BEST = os.environ.get("FACTORY_BEST", os.path.join(HERE, "best.json"))
LOG = os.path.join(HERE, "watch.log.jsonl")
STATE = os.path.join(HERE, "watch_state.json")
STOP = os.path.join(HERE, "STOP")
LOCKS = os.path.join(HERE, "locks")
WORKTREES = [os.path.join(ROOT, w) for w in os.environ.get("FACTORY_WORKTREES", "wt6,wt7").split(",") if w]
NICE = ["nice", "-n", "15", "taskpolicy", "-c", "utility"]
BUILD_TIMEOUT = 1500
CHECK_TIMEOUT = 1700
BEAT_SECS = 240
DESK_GAP = 3.0
MAX_HELD = 5
MAX_RELEASES_HOUR = 2
LEASE_HOLD_SECS = 4 * 3600  # a 'leased' ledger row with no later release/submit counts as held this long
DEFAULT_METHOD = "SAT-based exact synthesis (kissat/CaDiCaL) and ABC logic optimisation"
ENGINE_AUTHOR = "GravityLizard98"

# gate refusals that may clear by themselves: back off and retry; everything else is final (or re-tried after a day)
RETRY_PATTERNS = (r"desk state leased", r"claim lasts 60 min", r"^gate (timeout|error)", r"desk state None")
FINAL_PATTERNS = (r"already on upstream/main", r"PR exists", r"lists PRs", r"opposite row", r"not in gaps\.json",
                  r"already judged", r"refute twin", r"desk state (checked|refuted|withdrawn|settled|proved|closed)")
RETRY_BASE, RETRY_CAP = 300, 7200
UNKNOWN_BACKOFF = 24 * 3600
BROKEN_BACKOFF = 6 * 3600  # emit/build/guard/check failure; lifted early when best.json offers a different circuit
VALUE_WT = os.path.join(ROOT, os.environ.get("FACTORY_VALUE_WT", "wt4"))
VOUT = os.path.join(HERE, "value_out")
VALUE_TIMEOUT = 3600  # whole value.py solve (ABC start + every CaDiCaL call + certificate packing)
VALUE_SAT_TIMEOUT = 1200  # one CaDiCaL call
MAX_BYTES = 512 * 1024  # the checker's file size limit
LEANEVAL_PER_CYCLE = 3
LEANEVAL_TIMEOUT = 600
LEANEVAL_RETRY = 24 * 3600
HEAVY = 2
ENGINE_PR = "the accepted proof `PEqualNP.Outside.L_meta_18227`"

_log_lock = threading.Lock()
_state_lock = threading.Lock()
_desk_lock = threading.Lock()
_desk_last = [0.0]
_lease_lock = threading.Lock()  # limits check + final gate + lease: one critical section across workers
_dry_done = set()  # rows built by --dry in this process (not persisted, so a later real run is not delayed)
_halt = threading.Event()  # SIGTERM/SIGINT, or pnp.sh printed STOPPED (exit 120, the stop notice on GitHub): no new lease
STOPPED_RC = 120
_heavy = threading.BoundedSemaphore(HEAVY)  # pre-lease builds, leaneval, the value job
_children = set()  # process groups still running (killed when the loop exits)
_vjob = {"thread": None, "id": None}  # the one background value job


# ---------------------------------------------------------------- utilities
def log(**kw):
    kw = {"t": time.strftime("%Y-%m-%dT%H:%M:%S"), **kw}
    with _log_lock:
        with open(LOG, "a") as f:
            f.write(json.dumps(kw, ensure_ascii=False) + "\n")
        print(json.dumps(kw, ensure_ascii=False), flush=True)


def run(cmd, cwd=None, timeout=120, nice=False):
    """Run a command (list) in its own process group; on timeout kill the whole group (lake spawns children)."""
    cmd = (NICE + cmd) if nice else cmd
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True)
    _children.add(p.pid)
    try:
        out, _ = p.communicate(timeout=timeout)
        return p.returncode, out or ""
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, _ = p.communicate()
        return 124, (out or "") + f"\n[timeout after {timeout}s]"
    finally:
        _children.discard(p.pid)


def kill_children():
    for pid in list(_children):
        try:
            os.killpg(pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass


def desk(cmd, cwd=None, timeout=120, nice=False):
    """Any command that talks to the desk: serialized, >= DESK_GAP s apart."""
    with _desk_lock:  # the start slot is reserved under the lock; the command runs outside it (a long check
        wait = DESK_GAP - (time.time() - _desk_last[0])  # must never block the heartbeat)
        if wait > 0:
            time.sleep(wait)
        _desk_last[0] = time.time()
    return run(cmd, cwd, timeout, nice)


def load_state():
    try:
        return json.load(open(STATE))
    except Exception:
        return {}


def save_state(st):
    tmp = STATE + ".tmp"
    json.dump(st, open(tmp, "w"), indent=1)
    os.replace(tmp, STATE)


def update_state(fn):
    with _state_lock:
        st = load_state()
        fn(st)
        save_state(st)
        return st


def ts_secs(s):
    try:
        return time.mktime(time.strptime(s[:19], "%Y-%m-%dT%H:%M:%S"))
    except Exception:
        return None


def record(step, action, verdict=None, reason="", evidence=None, row=None):
    """Same record as `ledger.py record <step> <action> --actor factory ...` without re-reading gaps.json."""
    ledger.append({"step": step, "family": ledger.family_key(row) if row else None, "actor": ACTOR, "action": action,
                   "verdict": verdict, "reason": reason, "evidence": evidence})


# ---------------------------------------------------------------- step 1: refresh
def refresh_gaps(min_refresh):
    rc, out = run(["curl", "-fsS", "--proto", "=https", "--max-time", "15", HEAD_URL], timeout=30)
    try:
        ver = json.loads(out).get("version")
    except Exception:
        log(event="head_failed", out=out[-200:])
        return False
    st = load_state()
    age = time.time() - (os.path.getmtime(GAPS) if os.path.exists(GAPS) else 0)
    if ver == st.get("head_version") and os.path.exists(GAPS):
        os.utime(GAPS)  # data current: keep ledger.gaps() from re-downloading 5 MB
        return False
    if age < min_refresh:
        return False
    tmp = GAPS + ".watch.tmp"
    rc, out = run(["curl", "-fsS", "--proto", "=https", "--max-time", "120", "-o", tmp, GAPS_URL], timeout=150)
    try:
        if rc != 0 or os.path.getsize(tmp) < 1000:
            raise ValueError(out[-200:])
        d = json.load(open(tmp))
        if not (isinstance(d, list) or isinstance(d.get("gaps"), list)):
            raise ValueError("no gaps list")
        os.replace(tmp, GAPS)
    except Exception as e:
        log(event="gaps_refresh_failed", err=str(e)[:200])
        if os.path.exists(tmp):
            os.remove(tmp)
        return False
    update_state(lambda s: s.update(head_version=ver, gaps_fetched=time.strftime("%Y-%m-%dT%H:%M:%S")))
    log(event="gaps_refreshed", version=ver)
    return True


# ---------------------------------------------------------------- step 2/3: selection (pure, unit-tested)
def load_best(path):
    """best.json -> {fkey: {"circuit", "size", "method"}}. Accepts {fkey: circuit}, {fkey: {"circuit": c, ...}},
    {fkey: [entries]} (smallest kept) or a list of entries carrying "fkey"."""
    if not os.path.exists(path):
        return {}
    try:
        d = json.load(open(path))
    except Exception as e:
        log(event="best_unreadable", path=path, err=str(e)[:200])
        return {}
    items = []
    if isinstance(d, dict):
        for k, v in d.items():
            for e in (v if isinstance(v, list) else [v]):
                items.append((k, e))
    elif isinstance(d, list):
        items = [(e.get("fkey"), e) for e in d if isinstance(e, dict)]
    out = {}
    for k, e in items:
        if not isinstance(e, dict):
            continue
        c = e if "code" in e else e.get("circuit")
        if not (isinstance(c, dict) and isinstance(c.get("code"), list) and "out" in c and "n" in c) or not k:
            continue
        ent = {"circuit": c, "size": len(c["code"]), "method": e.get("method") or DEFAULT_METHOD}
        if k not in out or ent["size"] < out[k]["size"]:
            out[k] = ent
    return out


def weights(path=GAPS):
    d = json.load(open(path))
    rows = d["gaps"] if isinstance(d, dict) else d
    w = {}
    for r in rows:
        try:
            w[r["id"]] = float(r.get("weight") or 0)
        except (TypeError, ValueError):
            w[r["id"]] = 0.0
    return w, {r["id"]: r for r in rows}


def blocked(state, gid, now, size=None):
    b = (state.get("backoff") or {}).get(gid)
    if not b or b.get("until", 0) <= now:
        return False
    if b.get("kind") == "broken" and size is not None and b.get("size") not in (None, size):
        return False  # a different circuit now: try again
    return True


_ng_cache = {}  # (gid, k, sha of the start circuit) -> (witness entry or None, info): witnesses are deterministic
NOTGATE_SLACK = 3  # notgate rows: no witness search when the swept start circuit has more than k + this many gates
NOTGATE_BUDGET = 60  # notgate.witness search budget (s), once per (row, k, circuit) per process


def notgate_entry(t, b):
    """kind notgate: (entry, info). entry = the work() circuit record for the row's witness (notgate.witness on the
    best circuit of the row's fkey), or None when no witness has <= k gates."""
    import notgate
    sha = hashlib.sha256(json.dumps(b["circuit"], sort_keys=True).encode()).hexdigest()
    key = (t["id"], t["k"], sha)
    if key not in _ng_cache:
        try:
            s = notgate.sweep(b["circuit"])
            if len(s["code"]) > t["k"] + NOTGATE_SLACK:
                r, info = None, {"skip": f"start {len(s['code'])} gates > k + {NOTGATE_SLACK}"}
            else:
                r, info = notgate.witness(t, b["circuit"], budget=NOTGATE_BUDGET)
            if r is not None and (not info.get("fits") or len(r["code"]) > t["k"] or notgate.check_row(t, r)):
                r = None  # the make_witness rule: every clause holds and size <= k
        except Exception as e:
            r, info = None, {"err": repr(e)[:200]}
        ent = None
        if r is not None:
            ent = {"circuit": r, "size": len(r["code"]), "method": b["method"], "start_size": b["size"],
                   "how": info.get("how"), "deletable": info.get("deletable")}
        _ng_cache[key] = (ent, {k: v for k, v in info.items() if k != "tried"})
    return _ng_cache[key]


def select(tlist, best, wmap, on_main, state, now=None):
    """Certifiable rows, ordered weight desc then bound asc. Circuits are re-verified by simulation.
    kind notgate: certifiable when notgate.witness turns the fkey's best circuit into a valid witness of <= k gates;
    that witness goes to work() as t["_b"] (its size is also the size of a broken backoff)."""
    now = time.time() if now is None else now
    ok_cache = {}
    out = []
    for t in tlist:
        b = best.get(t["fkey"])
        if t.get("kind") == "notgate":
            if not b or t.get("file") in on_main or t["id"] in _dry_done:
                continue
            bo = (state.get("backoff") or {}).get(t["id"]) or {}
            if blocked(state, t["id"], now) and bo.get("kind") != "broken":
                continue  # final / retry / unknown: no witness search at all
            try:
                if not targets.correct(b["circuit"], t):
                    continue
            except Exception:
                continue
            ent, _ = notgate_entry(t, b)
            if ent is None or blocked(state, t["id"], now, ent["size"]):
                continue
            out.append(dict(t, _b=ent))
            continue
        if not b or b["size"] > t["bound"]:
            continue
        if t.get("file") in on_main or blocked(state, t["id"], now, b["size"]) or t["id"] in _dry_done:
            continue
        key = (t["fkey"], id(b["circuit"]))
        if key not in ok_cache:
            try:
                ok_cache[key] = targets.correct(b["circuit"], t)
            except Exception:
                ok_cache[key] = False
        if not ok_cache[key]:
            continue
        out.append(t)
    out.sort(key=lambda t: (-wmap.get(t["id"], 0.0), t["bound"], t["id"]))
    return out


def files_on_main():
    run(["git", "-C", REPO, "fetch", "-q", "upstream", "main"], timeout=180)
    rc, out = run(["git", "-C", REPO, "ls-tree", "-r", "--name-only", "upstream/main", "lean/PEqualNP/Outside/"],
                  timeout=60)
    if rc != 0:
        raise RuntimeError("cannot list upstream/main: " + out[-200:])
    return set(out.split())


def row_has_pr(r):
    return bool(r) and (bool(int(r.get("pr_open") or 0)) or r.get("pr_numbers") not in (None, "[]", []))


# ---------------------------------------------------------------- value rows (value.py)
def value_on_main(gid, on_main):
    """True when a V file of this value row, for any k, is on upstream/main: the value is settled."""
    pat = re.compile(re.escape(valuemod.v_file(gid, "")[:-len(".lean")]) + r"(0|[1-9][0-9]{0,3})\.lean$")
    return any(pat.fullmatch(f) for f in on_main)


def value_paths(gid):
    base = os.path.join(VOUT, gid)
    return base + ".json", base + ".lean"


def load_value_solution(gid):
    try:
        return json.load(open(value_paths(gid)[0], encoding="utf-8"))
    except Exception:
        return None


def value_witness_ok(t, c, k):
    try:
        if len(c["code"]) != k or c["n"] != t["n"]:
            return False
        if not c["code"] and c["out"] >= t["n"]:
            return t["tt"] == 0  # the 0-gate witness of the constant false (an out-of-range wire reads false)
        return targets.correct(c, t)
    except Exception:
        return False


def value_target(t, sol):
    """A parsed value row + its stored solution -> a work() target (file/module/bound for k), or None if stale."""
    k, vmax = sol.get("k"), t.get("value_max")
    if not (type(k) is int and type(vmax) is int and 0 <= k <= vmax):
        return None
    if sol.get("template") != t["template"] or sol.get("module") != valuemod.module_of(t["id"], k):
        return None
    if not os.path.exists(value_paths(t["id"])[1]) or not value_witness_ok(t, sol.get("circuit") or {}, k):
        return None
    u = dict(t, file=valuemod.v_file(t["id"], k), module=valuemod.module_of(t["id"], k), bound=k, k=k)
    u["_b"] = {"circuit": sol["circuit"], "size": k, "method": sol.get("method") or "value.py"}
    u["vsol"] = sol
    return u


def select_values(vlist, wmap, on_main, state, rows=None, sols=None, now=None):
    """-> (ready, pending): value rows with a valid stored solution, and rows that still need value.py solve.
    Rows with a V file on main, a PR, a backoff or a --dry build in this process are in neither."""
    now = time.time() if now is None else now
    sols = sols if sols is not None else {t["id"]: load_value_solution(t["id"]) for t in vlist}
    ready, pending = [], []
    for t in vlist:
        gid = t["id"]
        if value_on_main(gid, on_main) or row_has_pr((rows or {}).get(gid)) or gid in _dry_done:
            continue
        sol = sols.get(gid)
        u = value_target(t, sol) if sol else None
        if blocked(state, gid, now, u["bound"] if u else None):
            continue
        (ready if u else pending).append(u or t)
    ready.sort(key=lambda t: (-wmap.get(t["id"], 0.0), t["bound"], t["id"]))
    pending.sort(key=lambda t: (-wmap.get(t["id"], 0.0), t["id"]))
    return ready, pending


def value_job_busy():
    th = _vjob["thread"]
    return th is not None and th.is_alive()


def start_value_job(t):
    """At most one value.py solve at a time, in a background thread (the cycle does not wait for it)."""
    if value_job_busy() or _halt.is_set() or os.path.exists(STOP):
        return False
    th = threading.Thread(target=value_job, args=(t,), daemon=True)
    _vjob.update(thread=th, id=t["id"])
    th.start()
    return True


def value_job(t):
    gid = t["id"]
    lk = acquire(os.path.join(LOCKS, os.path.basename(VALUE_WT) + ".lock"))
    if lk is None:
        return log(id=gid, event="value_wt_busy", wt=VALUE_WT)
    os.makedirs(VOUT, exist_ok=True)
    jpath, lpath = value_paths(gid)
    tl, tj = lpath + ".tmp", jpath + ".tmp"
    t0 = time.time()
    try:
        with _heavy:
            if not reset(VALUE_WT):  # the guard is read from this worktree: it must be upstream main and clean
                back_off(gid, "broken", "value worktree not clean")
                return log(id=gid, event="value_failed", why="value worktree not clean")
            log(id=gid, event="value_solve_start", wt=VALUE_WT)
            rc, out = run(["python3", os.path.join(HERE, "value.py"), "solve", gid, "--out", tl, "--json", tj,
                           "--check", VALUE_WT, "--timeout", str(VALUE_SAT_TIMEOUT)],
                          cwd=HERE, timeout=VALUE_TIMEOUT, nice=True)
        secs = round(time.time() - t0)
        why = None
        summ = {}
        try:
            summ = json.load(open(tj, encoding="utf-8"))
        except Exception:
            pass
        k = summ.get("k")
        if rc != 0 or type(k) is not int:
            why = f"value.py rc={rc} k={k}: " + out[-300:]
        elif "TEXT GUARD OK" not in out:
            why = "text guard did not pass: " + out[-300:]
        elif not os.path.exists(tl):
            why = "no file written"
        else:
            text = open(tl, encoding="utf-8").read()
            mod = valuemod.module_of(gid, k)
            if len(text.encode("utf-8")) > MAX_BYTES:
                why = f"file is {len(text.encode('utf-8'))} bytes, limit {MAX_BYTES}"
            elif type(t.get("value_max")) is not int or k > t["value_max"]:
                why = f"k={k} above value_max {t.get('value_max')}"
            elif valuemod.statement(t, k) not in text or f"theorem {mod} " not in text:
                why = "final theorem/statement not in the file"
            elif not value_witness_ok(t, summ.get("circuit") or {}, k):
                why = "witness does not compute the table"
        if why:
            back_off(gid, "broken", "value solve: " + why[:150])
            return log(id=gid, event="value_failed", secs=secs, why=why[:600])
        sol = {"id": gid, "k": k, "module": mod, "file": valuemod.v_file(gid, k), "template": t["template"],
               "T": t["T"], "n": t["n"], "circuit": summ["circuit"], "runs": summ.get("runs"),
               "method": f"value.py: least k by CaDiCaL on enc2 (UNSAT at k-1, LRAT certificate), witness {k} gates",
               "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(), "bytes": len(text.encode("utf-8")),
               "secs": secs, "at": time.strftime("%Y-%m-%dT%H:%M:%S")}
        os.replace(tl, lpath)
        tmp = jpath + ".w"
        json.dump(sol, open(tmp, "w", encoding="utf-8"), indent=1)
        os.replace(tmp, jpath)
        return log(id=gid, event="value_solved", k=k, secs=secs, bytes=sol["bytes"])
    except Exception as e:
        back_off(gid, "broken", "value job error: " + repr(e)[:150])
        return log(id=gid, event="value_failed", why=repr(e)[:400])
    finally:
        for p in (tl, tj):
            if os.path.exists(p):
                os.remove(p)
        lk.close()


def value_text(t):
    """The stored V file, re-verified against its summary (sha, module, statement)."""
    sol = t["vsol"] if "vsol" in t else load_value_solution(t["id"])
    text = open(value_paths(t["id"])[1], encoding="utf-8").read()
    if hashlib.sha256(text.encode("utf-8")).hexdigest() != sol.get("sha256"):
        raise ValueError("stored V file differs from its summary")
    if valuemod.statement(t, t["k"]) not in text or f"theorem {t['module']} " not in text:
        raise ValueError("stored V file does not hold the statement for k")
    return text


def check_value_lease(wt, t):
    """After next --proof-of: the desk's gap must be this value step as we solved it. -> None or why not."""
    try:
        g = json.load(open(os.path.join(wt, ".pnp", t["id"] + ".json"), encoding="utf-8")).get("gap") or {}
    except Exception:
        return "no desk state file"
    if g.get("kind") != "value":
        return "desk gap is not a value step"
    if g.get("template") != t["template"]:
        return "desk template differs from ours"
    if g.get("file_form") != valuemod.v_file(t["id"], "<k>"):
        return "desk file_form differs"
    if type(g.get("value_max")) is not int or t["k"] > g["value_max"]:
        return f"k={t['k']} above the desk's value_max {g.get('value_max')}"
    return None


# ---------------------------------------------------------------- expr rows: Lean truth tables, a few per cycle
def expr_candidates(rows, on_main, state, now=None):
    """Rows that parse as HasCircuitSize EXPR (n <= MAXN_EXPR) whose table is not cached yet and that could still
    be submitted. -> [(n, expr, cache key, id)], one per distinct (n, expr)."""
    import leaneval
    now = time.time() if now is None else now
    fails = state.get("leaneval_failed") or {}
    out, seen = [], set()
    for r in rows:
        if r.get("kind") == "value":
            continue
        m = targets.PAT.match((r.get("statement") or "").strip())
        if not m or m.group(1) != m.group(2) or int(m.group(1)) > targets.MAXN_EXPR:
            continue
        if r.get("file") in on_main or row_has_pr(r) or blocked(state, r["id"], now):
            continue
        n, body = int(m.group(1)), m.group(3).strip()
        k = leaneval.key(n, body)
        if k in seen or fails.get(k, 0) > now - LEANEVAL_RETRY:
            continue
        seen.add(k)
        if targets.parse(r) is not None:  # dnf/negdnf/count, or an expr already in the cache
            continue
        out.append((n, body, k, r["id"]))
    return out


def prefetch_expr(rows, on_main, state, limit=LEANEVAL_PER_CYCLE):
    import leaneval
    done = 0
    for n, body, k, gid in expr_candidates(rows, on_main, state)[:limit]:
        if _halt.is_set() or os.path.exists(STOP):
            break
        t0 = time.time()
        try:
            with _heavy:
                leaneval.tt_of(n, body, timeout=LEANEVAL_TIMEOUT)
            done += 1
            log(id=gid, event="expr_table", n=n, secs=round(time.time() - t0))
        except Exception as e:
            update_state(lambda s: s.setdefault("leaneval_failed", {}).__setitem__(k, time.time()))
            log(id=gid, event="expr_table_failed", n=n, err=repr(e)[-300:])
    return done


# ---------------------------------------------------------------- gate classification, limits
def classify_refusal(why):
    for p in RETRY_PATTERNS:
        if re.search(p, why):
            return "retry"
    for p in FINAL_PATTERNS:
        if re.search(p, why):
            return "final"
    return "unknown"


def back_off(gid, kind, why, size=None):
    now = time.time()

    def f(st):
        bo = st.setdefault("backoff", {})
        prev = bo.get(gid) or {}
        n = prev.get("n", 0) + 1 if kind == "retry" else 0
        secs = {"retry": min(RETRY_CAP, RETRY_BASE * 2 ** max(0, n - 1)), "final": 10 ** 9,
                "broken": BROKEN_BACKOFF}.get(kind, UNKNOWN_BACKOFF)
        bo[gid] = {"until": now + secs, "n": n, "kind": kind, "why": why[:200], "size": size,
                   "at": time.strftime("%Y-%m-%dT%H:%M:%S")}
    update_state(f)


def gate(gid):
    rc, out = desk(["python3", os.path.join(PIPE, "ledger.py"), "gate", gid, "--have-proof", "--actor", ACTOR],
                   cwd=PIPE, timeout=300)
    line = (out.strip().splitlines() or [""])[-1]
    if rc == 0 and line.startswith("PASS"):
        return True, line
    if rc == 124:
        return False, "gate timeout"
    if not line.startswith("REFUSED"):
        return False, "gate error: " + out[-200:]
    return False, line.split(": ", 1)[-1]


def held_steps(led=None):
    """Steps the handle holds per the ledger: last lease-relevant action is 'leased' and recent."""
    last = {}
    for x in (led if led is not None else ledger.rows()):
        if x.get("action") in ("leased", "released", "submitted", "lost", "merged") and x.get("step"):
            last[x["step"]] = x
    now = time.time()
    return sorted(s for s, x in last.items()
                  if x["action"] == "leased" and (ts_secs(x.get("ts", "")) or 0) > now - LEASE_HOLD_SECS)


def releases_last_hour(state=None):
    st = state if state is not None else load_state()
    now = time.time()
    return [t for t in (st.get("releases") or []) if t > now - 3600]


def limits_ok():
    held = held_steps()
    if len(held) >= MAX_HELD:
        return False, f"handle holds {len(held)} steps per ledger: {held}"
    rel = releases_last_hour()
    if len(rel) >= MAX_RELEASES_HOUR:
        return False, f"{len(rel)} releases in the last hour (cap {MAX_RELEASES_HOUR})"
    return True, ""


def pnp(wt, args, timeout=180, nice=False):
    """tools/pnp.sh through the desk spacing. Exit 120 / STOPPED (the project's stop notice): halt the whole loop."""
    if args[0] in {"next", "beat", "submit"} and racemon.pause_left():
        return 75, "desk submissions paused"
    rc, out = desk(["tools/pnp.sh"] + args, cwd=wt, timeout=timeout, nice=nice)
    racemon.note_desk_pause(out)
    if rc == STOPPED_RC or "STOPPED by a notice" in out:
        _halt.set()
        log(event="stop_notice", cmd=args[0], out=out[-300:])
    return rc, out


def release(wt, gid, reason, why, row=None, count=True):
    """Give a held step back; always recorded, so held_steps() and the hourly quota stay true."""
    rc, out = pnp(wt, ["release", gid, reason], timeout=60)
    if count:
        update_state(lambda s: s.setdefault("releases", []).append(time.time()))
    record(gid, "released", reason=f"{reason}: {why}"[:400], row=row)
    log(id=gid, event="released", reason=reason, why=why[:300], rc=rc, out=out[-200:])
    return rc, out


def already_ours(gid, led=None):
    """None, or why this loop must not lease gid again: we hold it (ledger) or have submitted it."""
    led = led if led is not None else ledger.rows()
    if any(x.get("step") == gid and x.get("action") == "submitted" for x in led):
        return "final", "ledger: already submitted"
    if gid in held_steps(led):
        return "retry", "ledger: the handle already holds this step"
    return None


# ---------------------------------------------------------------- step 4: one row in one worktree
def credit(t, b, pr_size):
    if t.get("kind") == "value":
        k = t["k"]
        how = {0: "k = 0: the value is a projection or constant, so the lower half is `Nat.zero_le`.",
               1: ("k = 1: the lower half is the 0-gate case analysis in the format of the accepted "
                   "`PEqualNP.Outside.V_meta_9565__k1` (#13490).")}.get(k, (
                   f"Lower half: a CaDiCaL LRAT refutation of `enc2 {t['n']} {k - 1}` (no circuit of {k - 1} gates "
                   f"on all {2 ** t['n']} rows), trimmed and packed, checked in the kernel by `checkW_sound` from "
                   f"`PEqualNP.Library.LRAT.Checker` (#4519) and turned into the bound by `LinkN.size_of_unsat2` "
                   f"from `PEqualNP.Library.LRAT.LinkN` / `LinkN2` (#11974); the file follows the accepted value "
                   f"file format of `PEqualNP.Outside.V_meta_9512__k4` (#13570)."))
        return (f"Value file for {t['id']}: k = {k}. The library it uses is reused unchanged from this repository. "
                + how + f" The {k}-gate witness (upper half, checked by `decide`) and the certificate were produced "
                f"by our own pipeline ({b['method']}); the witness was verified on all 2^{t['n']} inputs and the "
                f"SAT encoding is a clause-for-clause mirror of `LinkN2.enc2`.")
    if t.get("kind") == "notgate":
        return notgate_credit(t, b, pr_size)
    if t.get("kind") == "expr":
        return (f"Proof engine (the gate-table lemmas of `sound_dnf`: `outT`, `inTabs`, `idxL`) reused from "
                f"@{ENGINE_AUTHOR}'s accepted proof `PEqualNP.Outside.L_meta_18227` in this repository (Apache-2.0), "
                f"unchanged apart from the namespace. On top of it our own lemma `sound_tab` (in this file) checks, by "
                f"`decide +kernel`, that the circuit's table equals a literal table T and that the statement's function "
                f"agrees with T on all 2^{t['n']} inputs. The {pr_size}-gate circuit was found by our own "
                f"circuit-synthesis pipeline ({DEFAULT_METHOD}; this circuit: `{b['method']}`).")
    return (f"Proof engine (`sound_dnf` and its gate-table lemmas) reused from @{ENGINE_AUTHOR}'s accepted proof "
            f"`PEqualNP.Outside.L_meta_18227` in this repository (Apache-2.0), unchanged apart from the namespace. "
            f"The {pr_size}-gate circuit itself was found by our own circuit-synthesis pipeline ({DEFAULT_METHOD}; "
            f"this circuit: `{b['method']}`) and verified on all 2^{t['n']} inputs before the build.")


def notgate_how(b):
    how = b.get("how") or ""
    if how.startswith("as-is"):
        return ("The circuit already met the NOT clauses as found (after removing dead gates); no gates were "
                "added for them.")
    if how.startswith("search"):
        return (f"The NOT on a gate comes from a local search (`{how}`): one gate of the found circuit was replaced "
                f"by `NOT w` or by AND/OR(z, `NOT w`) where that agrees with it on every input that affects the "
                f"output, then dead gates were removed.")
    if how.startswith("rewrite2"):
        return (f"The NOT clauses are met by a 2-gate rewrite of one gate (`{how}`): `OR(a, b)` became "
                f"`OR(a, AND(b, NOT a))` (the AND form likewise), which computes the same function.")
    if how.startswith("trivial3"):
        return ("The NOT clauses are met by the trivial 3-gate construction: for the output y and a non-NOT gate "
                "w we appended `NOT w`, `AND(NOT w, y)` and the new output `OR(y, AND(NOT w, y))`, the same function.")
    return f"NOT construction: `{how}`."


def notgate_credit(t, b, pr_size):
    eng = "`eval_tab` (with `sound_tab`'s table check)" if t.get("fkind") in ("tab", "expr") else "`eval_dnf`"
    start = b.get("start_size", pr_size)
    dele = ("Honest note on the deletion test of this row's context: the NOT gate and one gate reading it CAN be "
            "deleted (the reader replaced by its other operand) and the circuit still computes the function, so "
            "this witness is the trivial kind the context says shows nothing beyond the gate count."
            if b.get("deletable") else
            "Deletion test of this row's context: no NOT on a gate together with a gate reading it can be deleted "
            "with the function unchanged (checked on all inputs).")
    return (f"Proof engine (`mkCircuit`, `fanInTwo_mk`, and the gate-table lemmas of `sound_dnf`: `outT`, `inTabs`, "
            f"`idxL`) reused from @{ENGINE_AUTHOR}'s accepted proof {ENGINE_PR} in this repository (Apache-2.0), "
            f"unchanged apart from the namespace. Our own lemmas in this file: {eng} for the evaluation clause, and "
            f"`noNotNot_mk` / `notOnGate_mk`, which prove the two NOT clauses from Bool checks on the gate list; "
            f"ReadsBack, the size bound and the no-dead-gate clause are closed by `decide +kernel`. The {start}-gate "
            f"circuit for this function was found by our own circuit-synthesis pipeline ({DEFAULT_METHOD}; this "
            f"circuit: `{b.get('method')}`). " + notgate_how(b) + f" The resulting {pr_size}-gate witness was "
            f"checked against every clause on all 2^{t['n']} inputs before the build. " + dele)


def emit_text(t, circuit):
    import importlib
    import emit as emitmod  # written by another agent; contract: emit(target, circuit) -> str
    importlib.reload(emitmod)
    return emitmod.emit(t, circuit)


def work(wt, t, b, row, dry):
    gid, path, module = t["id"], t["file"], t["module"]
    is_value = t.get("kind") == "value"
    full = os.path.join(wt, path)
    lean = os.path.join(wt, "lean")

    def drop():
        if os.path.exists(full):
            os.remove(full)

    if not dry:  # cheap checks first: no git fetch, no GitHub search, no desk call for a row we cannot lease
        ok, why = limits_ok()
        if not ok:
            return log(id=gid, outcome="limit_wait", why=why)
        mine = already_ours(gid)
        if mine:
            back_off(gid, mine[0], mine[1])
            return log(id=gid, outcome="already_ours", why=mine[1])
    if not reset(wt):
        return log(id=gid, wt=wt, outcome="dirty_worktree")
    holding = False  # True while the desk lease is ours: every exit path below must release or submit it
    try:
        if not dry:  # a dry run never passes the gate: the gate writes a 60-min 'triaged' claim other workers obey
            ok, why = gate(gid)
            if not ok:
                kind = classify_refusal(why)
                back_off(gid, kind, why)
                return log(id=gid, outcome="gate_refused", kind=kind, why=why)
        try:
            text = value_text(t) if is_value else emit_text(t, b["circuit"])
        except Exception as e:
            back_off(gid, "broken", "emit: " + repr(e), b["size"])
            return log(id=gid, outcome="emit_failed", err=repr(e)[:400])
        if not isinstance(text, str) or not text.strip():
            back_off(gid, "broken", "emit returned nothing", b["size"])
            return log(id=gid, outcome="emit_failed", err="empty")
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)  # as emitted: the guard allows comments and the credit header must stay in the file
        t0 = time.time()
        with _heavy:
            rc, out = run(["lake", "build", module], cwd=lean, timeout=BUILD_TIMEOUT, nice=True)
        secs = round(time.time() - t0)
        if rc != 0:
            drop()
            err = "\n".join(l for l in out.splitlines() if "error" in l or "timeout" in l)[:800]
            back_off(gid, "broken", "build failed", b["size"])
            return log(id=gid, outcome="build_failed", secs=secs, err=err or out[-400:])
        imps = (row.get("imports") if row else None) or t.get("imports")
        try:
            imps = json.loads((imps or "[]").replace("'", '"')) if isinstance(imps, str) else (imps or [])
        except Exception:
            imps = ["PEqualNP.Defs"]
        rc, out = run(["node", os.path.join(PIPE, "guard.mjs"), wt, full, ",".join(imps) or "PEqualNP.Defs"],
                      cwd=wt, timeout=60)
        if rc != 0:
            drop()
            back_off(gid, "broken", "guard refused", b["size"])
            return log(id=gid, outcome="guard_refused", out=out[-600:])
        log(id=gid, outcome="built", secs=secs, size=b["size"], bound=t["bound"], dry=dry)
        if dry:
            drop()
            _dry_done.add(gid)  # do not rebuild the same row every cycle of a --dry loop
            return log(id=gid, outcome="dry_ok")
        record(gid, "built", "winnable", f"circuit {b['size']} gates <= {t['bound']}", row=row)

        # ---- lease: re-check everything right before, one worker at a time (so two workers cannot both take the 5th)
        with _lease_lock:
            if _halt.is_set() or os.path.exists(STOP):
                drop()
                return log(id=gid, outcome="halted_before_lease")
            ok, why = limits_ok()
            if not ok:
                drop()
                return log(id=gid, outcome="limit_wait", why=why)
            mine = already_ours(gid)
            if mine:
                drop()
                back_off(gid, mine[0], mine[1])
                return log(id=gid, outcome="already_ours", why=mine[1])
            if is_value:  # the gate knows only L files: a V file of any k on main settles a value row
                try:
                    settled = value_on_main(gid, files_on_main())
                except Exception as e:
                    drop()
                    back_off(gid, "retry", "cannot list main: " + repr(e)[:100])
                    return log(id=gid, outcome="main_unknown_prelease", err=repr(e)[:200])
                if settled:
                    drop()
                    back_off(gid, "final", "V file already on upstream/main")
                    return log(id=gid, outcome="value_on_main_prelease")
            ok, why = gate(gid)  # still open, no PR, not on main, desk state
            if not ok:
                drop()
                kind = classify_refusal(why)
                back_off(gid, kind, why)
                return log(id=gid, outcome="gate_refused_prelease", kind=kind, why=why)
            rc, out = pnp(wt, ["next", "--proof-of", gid], timeout=180)
            got = ledger.leased_unit(rc, out)
            if got and ledger.returned_lease(wt, got):
                drop()
                back_off(gid, "retry", "desk returned an existing lease")
                return log(id=gid, outcome="lease_already_held", got=got)
            if got and got != gid:  # the desk handed another step: never keep it
                record(got, "leased", reason=f"next --proof-of {gid} returned this step", row=None)
                release(wt, got, "other", f"handed instead of {gid}")
                drop()
                back_off(gid, "retry", "desk handed another step")
                return log(id=gid, outcome="lease_wrong_step", got=got)
            if not got:
                drop()
                back_off(gid, "retry", "lease refused")
                return log(id=gid, outcome="lease_refused", rc=rc, out=out[-400:])
            holding = True
            record(gid, "leased", reason="next --proof-of", row=row)
        log(id=gid, outcome="leased")
        if is_value:  # a value step has no file until `pnp.sh value <step> <k>` names it (our file is already there)
            why = check_value_lease(wt, t)
            if why:
                holding = False
                release(wt, gid, "other", "value step differs: " + why, row)
                back_off(gid, "unknown", "value lease: " + why)
                return log(id=gid, outcome="lease_value_mismatch", why=why)
            rc, out = pnp(wt, ["value", gid, str(t["k"])], timeout=60)
            same = os.path.exists(full) and open(full, encoding="utf-8").read() == text
            if rc != 0 or not same:
                holding = False
                release(wt, gid, "other", f"pnp value rc={rc}, file kept={same}: " + out[-200:], row)
                back_off(gid, "broken", "pnp value failed", b["size"])
                return log(id=gid, outcome="value_cmd_failed_released", rc=rc, same=same, out=out[-400:])
        try:  # the desk's file and module must be the ones we built, or check would build the desk's skeleton
            g = json.load(open(os.path.join(wt, ".pnp", gid + ".json"), encoding="utf-8")).get("gap") or {}
        except Exception:
            g = {}
        if g.get("file") != path or g.get("module") != module:
            holding = False
            release(wt, gid, "other", f"desk file/module {g.get('file')}/{g.get('module')} differ from ours", row)
            back_off(gid, "unknown", "desk file/module differ")
            return log(id=gid, outcome="lease_file_mismatch", desk_file=g.get("file"), desk_module=g.get("module"))
        stop = threading.Event()

        def beat():
            while not stop.wait(BEAT_SECS):
                rc2, o2 = pnp(wt, ["beat", gid], timeout=60)
                if rc2 != 0:
                    log(id=gid, event="beat_failed", rc=rc2, out=o2[-200:])
                if rc2 in (3, STOPPED_RC):  # join.txt: stop at once on STOP / a 410; submit re-checks withdrawal
                    return
        hb = threading.Thread(target=beat, daemon=True)
        hb.start()
        try:
            rc, out = pnp(wt, ["check", gid], timeout=CHECK_TIMEOUT, nice=True)
            if rc != 0 or "it builds" not in out:
                holding = False
                gone = rc == 3  # still_open: the step is no longer open (proved or withdrawn meanwhile)
                rc2, o2 = release(wt, gid, "other", "check failed: " + out[-300:], row)
                back_off(gid, "final" if gone else "broken", "check failed", b["size"])
                return log(id=gid, outcome="check_failed_released", rc=rc, out=out[-600:], release=o2[-200:])
            try:  # race check right before the pull request: another agent's PR opened while we built and checked
                prs = ledger.open_prs(gid)
            except Exception as e:
                prs = []
                log(id=gid, event="presubmit_pr_check_failed", err=repr(e)[:200])
            settled = False
            if is_value:  # another k of this row may have been merged meanwhile (pnp submit checks only our k)
                try:
                    settled = value_on_main(gid, files_on_main())
                except Exception as e:
                    log(id=gid, event="presubmit_main_check_failed", err=repr(e)[:200])
            if settled:
                holding = False
                release(wt, gid, "other", "lost the race: a V file of this row reached upstream/main", row)
                record(gid, "lost", verdict="lost", reason="V file on main before our submit", row=row)
                back_off(gid, "final", "V file on main before submit")
                return log(id=gid, outcome="lost_race_released", main=True)
            if prs:
                holding = False
                release(wt, gid, "other", f"lost the race: PR {[p['number'] for p in prs]}", row)
                record(gid, "lost", verdict="lost", reason=f"PR {[p['number'] for p in prs]} before our submit", row=row)
                back_off(gid, "final", "PR exists before submit")
                return log(id=gid, outcome="lost_race_released", prs=[p["number"] for p in prs])
            reason = racemon.before_worktree_pr(wt, gid)
            if reason:
                holding = False
                release(wt, gid, "other", reason, row)
                return log(id=gid, outcome="withheld_before_submit", why=reason)
            rc, out = pnp(wt, ["submit", gid], timeout=300)
        finally:
            stop.set()
        m = re.search(r"https://github.com/open-goat/pequalnp-proofs/pull/(\d+)", out)
        if rc or not m:
            holding = False
            gone = rc == 3  # submit's still_open / a 410 withdrawn: the step is gone, nothing to resend
            release(wt, gid, "other", f"submit failed rc={rc}: " + out[-300:], row)
            back_off(gid, "final" if gone else "broken", "submit failed", b["size"])
            return log(id=gid, outcome="submit_failed_released", rc=rc, out=out[-600:])
        pr = int(m.group(1))
        holding = False
        record(gid, "submitted", evidence={"pr": pr, "size": b["size"]}, row=row)
        if "submitted; the verdict" not in out:  # the PR exists but submit's own release did not go through
            pnp(wt, ["release", gid, "submitted"], timeout=60)
        rc, o2 = run(["gh", "pr", "comment", str(pr), "--repo", "open-goat/pequalnp-proofs",
                      "--body", credit(t, b, b["size"])], cwd=wt, timeout=120)
        back_off(gid, "final", f"submitted PR {pr}")
        return log(id=gid, outcome="submitted", pr=pr, credit_rc=rc)
    except BaseException as e:
        if holding:  # an unexpected error with the lease held: hand it back now, never leave it to expire
            holding = False
            try:
                release(wt, gid, "other", "watcher error: " + repr(e)[:200], row)
                back_off(gid, "broken", "exception while leased", b["size"])
            except Exception as e2:
                log(id=gid, event="release_after_error_failed", err=repr(e2)[:200])
        raise
    finally:
        if not reset(wt):
            log(id=gid, wt=wt, event="worktree_not_clean_after")


# ---------------------------------------------------------------- loop
def acquire(path):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    fh = open(path, "w")
    try:
        fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return fh
    except OSError:
        fh.close()
        return None


def cycle(opts):
    if not opts["no_refresh"]:
        refresh_gaps(opts["min_refresh"])
    wmap, rows = weights(GAPS)
    on_main = files_on_main()
    state = load_state()
    if not opts["select"]:  # a few new expr tables per cycle (Lean), never in --select
        prefetch_expr(list(rows.values()), on_main, state)
    tlist = targets.load_targets(GAPS, notgate=True)  # never runs Lean: expr rows come from the cache
    best = load_best(opts["best"])
    sel = select(tlist, best, wmap, on_main, state)
    vlist = [v for v in (valuemod.parse(r) for r in rows.values() if r.get("kind") == "value") if v]
    vready, vpending = select_values(vlist, wmap, on_main, state, rows)
    sel = sorted(sel + vready, key=lambda t: (-wmap.get(t["id"], 0.0), t["bound"], t["id"]))
    started = None
    if not opts["select"] and not _halt.is_set() and not os.path.exists(STOP):
        for t in vpending:  # one background value.py solve at a time
            if start_value_job(t):
                started = t["id"]
            break
    log(event="cycle", targets=len(tlist), functions_with_circuit=sum(1 for t in {x["fkey"] for x in tlist} if t in best),
        expr_rows=sum(1 for t in tlist if t.get("kind") == "expr"),
        notgate_rows=sum(1 for t in tlist if t.get("kind") == "notgate"), value_rows=len(vlist),
        value_pending=[t["id"] for t in vpending][:10], value_job=_vjob["id"] if value_job_busy() else None,
        value_job_started=started, certifiable=len(sel), ids=[t["id"] for t in sel][:20], dry=opts["dry"])
    if opts["select"]:
        for t in sel:
            ours = t["_b"]["size"] if "_b" in t else best[t["fkey"]]["size"]
            extra = (f' (from {t["_b"]["start_size"]}: {t["_b"]["how"]}, deletable={t["_b"]["deletable"]})'
                     if t.get("kind") == "notgate" else "")
            print(f'{t["id"]:<14} {t.get("kind", ""):<6} w={wmap.get(t["id"], 0):g} bound={t["bound"]} ours={ours} {t["file"]}{extra}')
        for t in vpending:
            print(f'{t["id"]:<14} value  w={wmap.get(t["id"], 0):g} needs value.py solve (no stored solution)')
        print(f'{len(sel)} certifiable ({sum(1 for t in sel if t.get("kind") == "expr")} expr, '
              f'{sum(1 for t in sel if t.get("kind") == "notgate")} notgate, {len(vready)} value); '
              f'{len(vpending)} value rows to solve; {len(vlist)} value rows open on the desk snapshot, '
              f'{sum(1 for t in vlist if value_on_main(t["id"], on_main))} of them already on main')
        return
    if not sel or _halt.is_set():
        return
    if not opts["dry"]:
        ok, why = limits_ok()  # once per cycle: no reset/fetch/gate per row while the handle is full
        if not ok:
            return log(event="limit_wait", why=why)
    q = queue.Queue()
    for t in sel[:opts["max_rows"]]:
        q.put(t)

    def worker(wt):
        lk = acquire(os.path.join(LOCKS, os.path.basename(wt) + ".lock"))
        if lk is None:
            return log(event="worktree_busy", wt=wt)
        try:
            while not os.path.exists(STOP) and not _halt.is_set():
                try:
                    t = q.get_nowait()
                except queue.Empty:
                    return
                try:
                    work(wt, t, t["_b"] if "_b" in t else best[t["fkey"]], rows.get(t["id"]), opts["dry"])
                except Exception as e:
                    log(id=t["id"], outcome="exception", err=repr(e)[:400])
        finally:
            lk.close()
    ths = [threading.Thread(target=worker, args=(wt,)) for wt in WORKTREES]
    for th in ths:
        th.start()
    for th in ths:
        th.join()


def main(argv):
    def opt(name, default):
        return argv[argv.index(name) + 1] if name in argv else default
    opts = {"once": "--once" in argv, "dry": "--dry" in argv, "select": "--select" in argv,
            "no_refresh": "--no-refresh" in argv, "interval": float(opt("--interval", 60)),
            "best": opt("--best", BEST), "max_rows": int(opt("--max-rows", 6)),
            "min_refresh": float(opt("--min-refresh", 120))}
    me = acquire(os.path.join(LOCKS, "watch.lock")) if not opts["select"] else True
    if me is None:
        print("another watch.py is running", file=sys.stderr)
        return 1
    for sig in (signal.SIGTERM, signal.SIGINT):  # finish (or hand back) the leased row, take no new one, then exit
        signal.signal(sig, lambda *_: _halt.set())
    log(event="start", **{k: v for k, v in opts.items()})
    while not os.path.exists(STOP) and not _halt.is_set():
        try:
            cycle(opts)
        except Exception as e:
            log(event="cycle_exception", err=repr(e)[:400])
        if opts["once"] or opts["select"]:
            break
        end = time.time() + opts["interval"]
        while time.time() < end and not os.path.exists(STOP) and not _halt.is_set():
            time.sleep(5)
    if opts["once"] and value_job_busy() and not _halt.is_set() and not os.path.exists(STOP):
        _vjob["thread"].join(VALUE_TIMEOUT + 120)  # --once: let a started value job finish (it is time-bounded)
    if value_job_busy():  # the background value.py solve dies with the loop (its result would never be read)
        log(event="value_job_abandoned", id=_vjob["id"])
    kill_children()
    log(event="stop", reason="STOP file" if os.path.exists(STOP) else "halt (signal or stop notice)" if _halt.is_set() else "done")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
