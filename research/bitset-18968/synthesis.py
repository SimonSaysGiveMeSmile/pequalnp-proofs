"""Synthesize the suffix directly on the bit columns of the ordinary desk assignment."""

from itertools import combinations
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
SEED = 34638844649535
GOAL = 4503599627370495
NEED = GOAL & ~SEED


def sources():
    statement = json.loads((HERE / "statement.json").read_bytes())["statement"]
    words = re.findall(r"\[(?:\(\d+ : ℕ\),?\s*){8,}\]", statement)
    assert len(words) == 2
    banks = []
    periodic = (2**676-1)//8191
    for word in words:
        value = 0
        for digit in re.findall(r"\((\d+) : ℕ\)", word):
            value = value * 10**19 + int(digit)
        for shift in range(13):
            lo = ((value >> (13-shift)) & (((1<<shift)-1)*periodic))
            hi = ((value << shift) & ((8192-(1<<shift))*periodic))
            banks.append(lo | hi)
    banks.extend(banks[i] | banks[i+1] for i in range(6))
    banks.extend(banks[i+3] | banks[(i+9)%13] for i in range(6))
    banks.extend(banks[26+i] | banks[32+i] for i in range(6))
    return {**dict(enumerate(banks)),54:SEED}


def two_gates(bank, domain):
    """All formulas with at most two new gates after restricting to the requested rows."""
    first = {}
    for index, value in bank.items():
        first.setdefault(value & domain,index)
    all_values = first.copy()
    for (a, x), (b, y) in combinations(first.items(), 2):
        all_values.setdefault(a & b, ("and",x,y))
        all_values.setdefault(a | b, ("or",x,y))
    one = [(x,expr) for x,expr in all_values.items() if x not in first]
    for a, x in one:
        for b, y in first.items():
            all_values.setdefault(a & b, ("and",x,y))
            all_values.setdefault(a | b, ("or",x,y))
    return all_values


def gates(expressions):
    ops, memo = [], {}
    def wire(e):
        if isinstance(e,int):
            return e
        op, left, right = e
        u,v = sorted([wire(left),wire(right)])
        if u == v:
            return u
        key=(op,u,v)
        if key not in memo:
            memo[key]=55+len(ops)
            ops.append(key)
        return memo[key]
    outputs=[wire(e) for e in expressions]
    return ops, outputs


def disjoin(items):
    out,*rest=items
    for it in rest:
        out=("or",out,it)
    return out


def line_terms(bank):
    terms=[]
    for line in range(19,26):
        domain=bank[line] & ~SEED
        wanted=domain & NEED
        forms=two_gates(bank,domain)
        leaves=[p for p in range(13) if bank[p] & wanted]
        expression=forms.get(wanted,disjoin(leaves))
        terms.append(("and",line,expression))
    return terms


def report(expressions,bank):
    program,outputs=gates(expressions)
    values=bank.copy()
    for i,(op,u,v) in enumerate(program,55):
        values[i]=values[u] & values[v] if op=="and" else values[u] | values[v]
    return {"suffix_gates":len(program),"registered_budget":34,"output_wire":outputs[0],
            "output_equals_target":values[outputs[0]]==GOAL,"gates":program}


if __name__ == "__main__":
    bank=sources()
    print(json.dumps(report([disjoin([54,*line_terms(bank)])],bank),indent=2))
