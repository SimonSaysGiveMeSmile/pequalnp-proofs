"""Race several headless Claude attempts on one leased row; the first proof that compiles wins.

race(wt, gid, g) -> Lean text that compiled (no sorry / admit / axiom), or None.
Each attempt writes its candidate in a separate scratch directory. The coordinator sends the exact
candidate to hosted Lean, accepts the first checked proof, and stops the other attempts.

    python3 racer.py <wt> <gap id>       (manual test on a row already leased in <wt>/.pnp/<id>.json)
"""
import json, os, re, signal, subprocess, sys, tempfile, threading, time
from pathlib import Path
import hosted_check

HERE = os.path.dirname(os.path.abspath(__file__))
MODEL = os.environ.get("RACE_MODEL", "sonnet")
N = int(os.environ.get("RACE_N", "3"))
BUDGET = int(os.environ.get("RACE_BUDGET", "900"))
SLOTS = threading.Semaphore(int(os.environ.get("RACE_SLOTS", "2")))  # races at once (machine load)
SCRATCH = os.path.join(tempfile.gettempdir(), "pnp_race")
HINTS = [
    "Approach: if the statement asks for an explicit object (circuit, witness, counterexample), construct it "
    "concretely and close the side goals with `decide`, `decide +kernel`, `simp` or `native_decide`-free computation.",
    "Approach: first search the repository (lean/PEqualNP, especially lean/PEqualNP/Outside) for proofs of "
    "statements of the same shape and adapt the closest one.",
    "Approach: unfold the definitions involved (read them in lean/PEqualNP/Defs*) and give a structured proof "
    "with small helper lemmas inside your own namespace.",
]
BAD = re.compile(r"\b(sorry|admit)\b|^\s*axiom\b|native_decide", re.M)


def prompt(wt, gid, g, path, hint, references=""):
    name = gid.replace("-", "_")
    imps = g.get("imports") or ["PEqualNP.Defs"]
    if isinstance(imps, str):
        imps = json.loads(imps.replace("'", '"'))
    return f"""Prove one Lean 4 theorem. Work fast; you have about {BUDGET // 60} minutes.

Write the complete file to: {path}
It must contain exactly this theorem (statement unchanged, character for character):

theorem PEqualNP.Outside.{name} : {g['statement']} := by
  ...

Imports allowed: {', '.join(imps)} (Mathlib too if needed). Put helpers in `namespace PEqualNP.Outside.{name}_aux`.
Forbidden: sorry, admit, axiom, native_decide, changing the statement.
Title: {g.get('title', '')}
Sketch from the desk: {g.get('sketch', '')}

Write the finished proof directly to the named file. The coordinator runs the Lean compiler and
proposition checker on GitHub Actions. Leave all compilation and tests to that runner.
Definitions live under {wt}/lean/PEqualNP (read-only for you; edit only {path}).
{hint}
Tools already here (use them, do not rewrite them): kissat and cadical are on PATH; Python helpers in
{HERE}: promise.py (exact SAT synthesis of AND/OR/NOT fan-in-2 circuits for n-by-m tables on the one-a-side
promise: `promise.synth(mask, k, n, m, timeout, mono)` -> (gates, output) | "UNSAT" | None; exact search only works for
small k, ~15 gates or fewer), twolit.py, mtable.py.  For large circuits use a greedy/cover construction in Python.
Do not use `sleep`.  Spend at most 3 minutes reading; write a first full candidate to {path} within 6 minutes and
save the complete candidate for the hosted checker when it is ready.
{references}
When the complete file is ready for CI, reply DONE. If you conclude the statement is false or out of reach, reply GIVEUP."""


def race(wt, gid, g, log=None):
    from fresh_lean.frontier import fresh_lease
    if log is None:
        log = lambda **event: print(event, flush=True)
    if not fresh_lease(gid):
        log(id=gid, event="race_skip_stale")
        return None
    with SLOTS:
        if not fresh_lease(gid):
            log(id=gid, event="race_skip_stale")
            return None
        return _race(wt, gid, g, log)


def _race(wt, gid, g, log):
    os.makedirs(SCRATCH, exist_ok=True)
    mod = gid.replace("-", "_")
    from fresh_lean.library import context_for
    references = context_for(g)
    procs, paths = [], []
    for i in range(N):
        d = tempfile.mkdtemp(prefix=f"{mod}_{i}_", dir=SCRATCH)
        p = os.path.join(d, f"{mod}.lean")
        paths.append(p)
        procs.append(subprocess.Popen(
            ["claude", "-p", prompt(wt, gid, g, p, HINTS[i % len(HINTS)], references), "--model", MODEL,
             "--permission-mode", "auto", "--add-dir", d, "--add-dir", wt,
             "--output-format", "stream-json", "--verbose"],
            cwd=d, stdin=subprocess.DEVNULL, stdout=open(os.path.join(d, "claude.log"), "w"), stderr=subprocess.STDOUT,
            start_new_session=True))
    log(id=gid, event="race_start", n=N, model=MODEL)
    seen, t0, win = {}, time.time(), None
    try:
        while time.time() - t0 < BUDGET and win is None:
            time.sleep(10)
            for i, (pr, p) in enumerate(zip(procs, paths)):
                if not os.path.exists(p):
                    continue
                m = os.path.getmtime(p)
                done = pr.poll() is not None
                # verify a candidate when its attempt finished, or it has been stable for 60 s
                if seen.get(i) == m or (not done and time.time() - m < 60):
                    continue
                seen[i] = m
                candidate = Path(p).read_bytes()
                if BAD.search(candidate.decode()):
                    continue
                rc, out = hosted_check.verify(wt, g, source_bytes=candidate, timeout=BUDGET)
                ok = rc == 0
                log(id=gid, event="race_check", attempt=i, ok=ok, secs=int(time.time() - t0))
                if ok:
                    win = candidate.decode()
                    break
            if all(pr.poll() is not None for pr in procs) and win is None and \
                    all(not os.path.exists(p) or seen.get(i) == os.path.getmtime(p) for i, p in enumerate(paths)):
                break
    finally:
        for pr in procs:
            if pr.poll() is None:
                try:
                    os.killpg(pr.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
    log(id=gid, event="race_end", won=win is not None, secs=int(time.time() - t0))
    return win


if __name__ == "__main__":
    wt, gid = sys.argv[1], sys.argv[2]
    g = json.load(open(os.path.join(wt, ".pnp", f"{gid}.json")))["gap"]
    r = race(wt, gid, g, log=lambda **kw: print(kw, flush=True))
    print(r if r else "NO PROOF")
