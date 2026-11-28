"""Synthesize a monotone six-input circuit for L-meta-40235.
The gate-selector CNF and decoding below come from our shared circuit factory.
"""
import itertools
import json
import subprocess
import sys
from pathlib import Path

AND, OR, NOT = 0, 1, 2

def essential(n, tt):
    out = []
    for i in range(n):
        for r in range(1 << n):
            if not (r >> i) & 1 and ((tt >> r) & 1) != ((tt >> (r | 1 << i)) & 1):
                out.append(i)
                break
    return out


class CNF:
    def __init__(self):
        self.nv = 0
        self.cls = []

    def var(self):
        self.nv += 1
        return self.nv

    def add(self, c):
        self.cls.append(c)

    def eo(self, vs):
        self.cls.append(list(vs))
        for a, b in itertools.combinations(vs, 2):
            self.cls.append([-a, -b])


def encode(n, tt, k, rows, allow_not=True):
    F = CNF()
    S, T, OP, ACT = [], [], [], []
    for j in range(k):
        m = n + j
        S.append([F.var() for _ in range(m)])
        T.append([F.var() for _ in range(m)])
        OP.append([F.var() for _ in range(3)])
        ACT.append(F.var())
    for j in range(k):
        m = n + j
        s, t, op, act = S[j], T[j], OP[j], ACT[j]
        F.eo(s); F.eo(t); F.eo(op)
        if not allow_not:
            F.add([-op[NOT]])
        for i in range(m):
            F.add([-op[NOT], -s[i], t[i]])                      # NOT: t = s
            for i2 in range(i + 1):
                F.add([op[NOT], -s[i], -t[i2]])                 # binary: s < t
        for jj in range(j):                                     # (3) no NOT of NOT
            F.add([-op[NOT], -s[n + jj], -OP[jj][NOT]])
        # padding
        if j + 1 < k:
            F.add([-act, ACT[j + 1]])
        else:
            F.add([act])
        F.add([act, op[AND]]); F.add([act, s[0]]); F.add([act, t[1 if n > 1 else 0]])
        for jj in range(j):
            F.add([-s[n + jj], ACT[jj]]); F.add([-t[n + jj], ACT[jj]])
    # (1) used
    for j in range(k - 1):
        w = n + j
        F.add([-ACT[j]] + [S[jj][w] for jj in range(j + 1, k)] + [T[jj][w] for jj in range(j + 1, k)])
    # (4) no duplicate NOTs
    for j in range(k):
        for jj in range(j + 1, k):
            for i in range(n + j):
                F.add([-OP[j][NOT], -OP[jj][NOT], -S[j][i], -S[jj][i]])
    # (5) essential inputs read
    for i in essential(n, tt):
        F.add([S[j][i] for j in range(k)] + [T[j][i] for j in range(k)])
    # (6) adjacent lex order on (s, t, op)
    for j in range(k - 1):
        w = n + j
        rd = [S[j + 1][w], T[j + 1][w]]
        a0 = -ACT[j]
        eqs, eqt = F.var(), F.var()
        for a in range(w):
            F.add([-S[j][a], -S[j + 1][a], eqs])
            F.add([-T[j][a], -T[j + 1][a], eqt])
            for b in range(a):
                F.add([a0, -S[j][a], -S[j + 1][b]] + rd)
                F.add([a0, -eqs, -T[j][a], -T[j + 1][b]] + rd)
        F.add([a0, -eqs, -eqt, OP[j][AND]] + rd)
        F.add([a0, -eqs, -eqt, OP[j + 1][OR]] + rd)
    # rows
    for r in rows:
        V = [F.var() for _ in range(k)]
        for j in range(k):
            p, q, v = F.var(), F.var(), V[j]
            for i in range(n + j):
                for sel, x in ((S[j][i], p), (T[j][i], q)):
                    if i < n:
                        F.add([-sel, x if (r >> i) & 1 else -x])
                    else:
                        F.add([-sel, -V[i - n], x]); F.add([-sel, V[i - n], -x])
            oa, oo, on = OP[j]
            F.cls += [[-oa, -v, p], [-oa, -v, q], [-oa, v, -p, -q],
                      [-oo, v, -p], [-oo, v, -q], [-oo, -v, p, q],
                      [-on, v, p], [-on, -v, -p]]
        F.add([V[k - 1]] if (tt >> r) & 1 else [-V[k - 1]])
    return F, (S, T, OP, ACT)


def decode(n, k, vs, model):
    S, T, OP, ACT = vs
    act = [j for j in range(k) if ACT[j] in model]
    pad = k - len(act)
    ren = lambda w: w if w < n else w - pad
    code = []
    for j in act:
        s = next(i for i, x in enumerate(S[j]) if x in model)
        t = next(i for i, x in enumerate(T[j]) if x in model)
        op = next(o for o in range(3) if OP[j][o] in model)
        code.append([op, [ren(s)] if op == NOT else [ren(s), ren(t)]])
    return {"n": n, "code": code, "out": n + len(code) - 1}



def main():
    bound = int(sys.argv[1])
    original_table = int(sys.argv[2])
    order = sys.argv[3]
    inputs = [int(i) for i in order]
    table = 0
    for new_row in range(64):
        original_row = sum(((new_row >> i) & 1) << old for i, old in enumerate(inputs))
        table |= ((original_table >> original_row) & 1) << new_row
    rows = []
    for a in range(64):
        value = (table >> a) & 1
        adjacent = [a ^ (1 << i) for i in range(6) if ((a >> i) & 1) == value]
        if all(((table >> b) & 1) != value for b in adjacent):
            rows.append(a)
    formula, selectors = encode(6, table, bound, rows, allow_not=False)
    for active in selectors[3]:
        formula.add([active])
    cnf = Path("monotone.cnf")
    with cnf.open("w") as fp:
        print("p cnf", formula.nv, len(formula.cls), file=fp)
        fp.writelines(" ".join(map(str,c))+" 0\n" for c in formula.cls)
    run = subprocess.run(["cadical", "-q", "-t", "420", str(cnf)], capture_output=True, text=True)
    status = next((line for line in run.stdout.splitlines() if line.startswith("s ")), "unknown")
    if run.returncode != 10:
        print("::notice title=Monotone search::" + status + " for input order " + order)
        return
    positive = {int(v) for line in run.stdout.splitlines() if line.startswith("v ")
                for v in line[2:].split() if int(v) > 0}
    candidate=decode(6,bound,selectors,positive)
    gates=[["and" if op==AND else "or",*(inputs[i] if i < 6 else i for i in args)]
           for op,args in candidate["code"]]
    print("::notice title=Monotone gate list::"+json.dumps(gates,separators=(",",":")))

if __name__ == "__main__":
    main()
