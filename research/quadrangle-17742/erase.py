"""Construct shared gate-deletion schedules under each incident pair set to false."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
LINES = [sum(1 << ((l + d) % 13) for d in (0, 1, 3, 9)) for l in range(13)]


def erase(gates, outputs, index, replacement):
    wire = 26 + index

    def redirect(i):
        if i == wire:
            return replacement
        return i - (i > wire)

    tail = [(op, redirect(a), redirect(b)) for op, a, b in gates[index + 1:]]
    return gates[:index] + tail, [redirect(i) for i in outputs]


def schedule(source, outputs, point, line):
    gates, outs = list(source), list(outputs)
    zero = {point, 13 + line}
    result = []
    while True:
        live = set(outs)
        for j in reversed(range(len(gates))):
            if 26 + j in live:
                live.update(gates[j][1:])
        prior = {}
        for j, (op, a, b) in enumerate(gates):
            key = (op, min(a, b), max(a, b))
            if 26 + j not in live:
                replacement, why = point, "unused"
            elif a == b:
                replacement, why = a, "identical inputs"
            elif a in zero or b in zero:
                if op == "and":
                    replacement, why = point, "AND with zero"
                else:
                    replacement = b if a in zero else a
                    why = "OR with zero"
            elif key in prior:
                replacement, why = prior[key], "earlier identical gate"
            else:
                prior[key] = 26 + j
                continue
            result.append((j, replacement, why))
            gates, outs = erase(gates, outs, j, replacement)
            break
        else:
            return result


def evaluate(gates, outputs, mask):
    w = [bool(mask >> j & 1) for j in range(26)]
    for op, a, b in gates:
        w.append(w[a] and w[b] if op == "and" else w[a] or w[b])
    return [w[i] for i in outputs]


def main():
    data = json.loads((HERE / "reference-circuit.json").read_bytes())
    gates, outputs = data["gates"], data["output_wires"]
    pairs = [(p, l) for l, mask in enumerate(LINES) for p in range(13) if mask >> p & 1]
    schedules = {pair: schedule(gates, outputs, *pair) for pair in pairs}
    quads = [sum(1 << p for p in q) for q in combinations(range(13), 4)]
    quads = [q for q in quads if all((l & q).bit_count() <= 2 for l in LINES)]
    miss = {q: sum(1 << l for l, mask in enumerate(LINES) if not mask & q) for q in quads}
    admissible = {q: {pair for pair in pairs if not (q >> pair[0] & 1 or miss[q] >> pair[1] & 1)}
                  for q in quads}
    accepts = {q: evaluate(gates, outputs, q | (miss[q] << 13)) for q in quads}
    a = [q for q in quads if accepts[q][0]]
    b = [q for q in quads if accepts[q][1]]
    quality = Counter(max(len(schedules[pair]) for pair in admissible[q] & admissible[r])
                      for q in a for r in b)
    possibilities = Counter(len(admissible[q] & admissible[r]) for q, r in combinations(quads, 2))
    answer = {
        "reference_gates": len(gates),
        "quadrangles": len(quads),
        "common_incident_choices_over_distinct_quadrangles": dict(sorted(possibilities.items())),
        "erased_count_over_all_incident_pairs": dict(sorted(Counter(map(len, schedules.values())).items())),
        "accepted_on_each_output": [len(a), len(b)],
        "accepted_on_both": len(set(a) & set(b)),
        "best_simultaneous_erasures_by_ordered_accepted_pair": dict(sorted(quality.items())),
        "schedules": [{"point": p, "line": l, "moves": s} for (p, l), s in schedules.items()],
    }
    (HERE / "schedules.json").write_text(json.dumps(answer, indent=2) + "\n")
    print(json.dumps({k: v for k, v in answer.items() if k != "schedules"}))


if __name__ == "__main__":
    main()
