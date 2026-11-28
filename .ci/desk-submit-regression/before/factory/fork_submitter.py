"""Every 1 s (git ls-remote, free of the API rate limit; the API pass runs only when a branch appears, or every 60 s): for each submit/L-* branch Codex pushed to SimonSaysGiveMeSmile/pequalnp-proofs that has no upstream PR
from us yet, open the PR at once (owner's instruction 2026-11-28: no waiting, no extra verification).
Skips only rows whose proof is already MERGED upstream by anyone (the intake would close ours unread).
Body: Codex's prefilled form in /private/tmp/pisnp*<id>* when present (carries the lease), else a short credit line.
Log: factory/fork_submitter.log   Stop: touch factory/STOP
"""
import glob, html, json, os, re, subprocess, time, urllib.parse
HERE = os.path.dirname(os.path.abspath(__file__))
LOG, STOP = os.path.join(HERE, "fork_submitter.log"), os.path.join(HERE, "STOP")
UP, FORK, ME = "open-goat/pequalnp-proofs", "SimonSaysGiveMeSmile/pequalnp-proofs", "SimonSaysGiveMeSmile"
TAIL = "\n🤖 Generated with [Claude Code](https://claude.com/claude-code)"


def gh(*a, timeout=60):
    r = subprocess.run(["gh", *a], capture_output=True, text=True, timeout=timeout)
    return r.returncode, (r.stdout + r.stderr).strip()


def log(**kw):
    kw["t"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    with open(LOG, "a") as f:
        f.write(json.dumps(kw) + "\n")


def body_for(step):
    num = step.split("-")[-1]
    for p in glob.glob(f"/private/tmp/pisnp*{num}*"):
        try:
            t = open(p, errors="ignore").read()
        except OSError:
            continue
        m = re.search(r"compare/main\.\.\.%s:pequalnp-proofs:submit/%s\?[^\s\"<]*" % (ME, re.escape(step)), t)
        if m:
            q = urllib.parse.parse_qs(urllib.parse.urlparse(html.unescape(m.group(0))).query)
            if q.get("body"):
                return q["body"][0] + TAIL
    return "Agent used: Codex (GPT-6)\n" + TAIL


def branches():
    try:
        r = subprocess.run(["git", "ls-remote", f"https://github.com/{FORK}", "refs/heads/submit/*"],
                           capture_output=True, text=True, timeout=20)
        return frozenset(l.split()[1] for l in r.stdout.splitlines() if l.strip()) if r.returncode == 0 else None
    except Exception:
        return None


def main():
    done = set()
    seen, last = None, 0
    while not os.path.exists(STOP):
        cur = branches()
        if cur is not None and cur == seen and time.time() - last < 60:
            time.sleep(1); continue
        if cur is not None and seen is not None and cur != seen:
            log(event="branch_change", new=sorted(cur - seen))
        seen, last = cur, time.time()
        try:
            rc, o = gh("api", f"repos/{FORK}/branches", "--paginate", "-q", ".[].name")
            steps = [b[len("submit/"):] for b in o.split() if b.startswith("submit/L-")] if rc == 0 else []
            rc, o = gh("pr", "list", "-R", UP, "--author", ME, "--state", "all", "--limit", "200",
                       "--json", "headRefName", "-q", ".[].headRefName")
            mine = set(o.split()) if rc == 0 else None
            for s in steps if mine is not None else []:
                if f"submit/{s}" in mine or s in done:
                    continue
                rc, o = gh("pr", "list", "-R", UP, "--state", "merged", "--search", f"{s} in:title",
                           "--json", "number,title", "-q", f'.[]|select(.title|startswith("{s}"))|.number')
                if rc == 0 and o.strip():
                    log(step=s, event="skip_merged_elsewhere", pr=o.split()[0]); done.add(s)
                    continue
                rc, o = gh("pr", "create", "-R", UP, "--base", "main", "--head", f"{ME}:submit/{s}",
                           "--title", s, "--body", body_for(s))
                log(step=s, event="pr_create", rc=rc, out=o[-300:])
                mine.add(f"submit/{s}")
        except Exception as e:
            log(event="error", err=repr(e)[:300])
        time.sleep(1)


if __name__ == "__main__":
    main()
