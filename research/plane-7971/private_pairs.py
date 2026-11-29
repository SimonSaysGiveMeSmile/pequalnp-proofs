"""Count incident pairs that must be accepted with both singleton inputs rejected."""

from collections import Counter
from itertools import combinations
import json

from star_witnesses import EDGES, ORDER, geometry


def count():
    raw = range(2 * ORDER)
    histogram = Counter()
    for size in range(3):
        for support in combinations(raw, size):
            mask = sum(1 << i for i in support)
            if not geometry(mask):
                continue
            compatible = {i for i in raw if geometry(mask | (1 << i))}
            forced = sum(p in compatible and ORDER + l in compatible for p, l in EDGES)
            kind = ["empty", "singleton", "pair"][size]
            if size == 2:
                if support[1] < ORDER:
                    kind = "two points"
                elif support[0] >= ORDER:
                    kind = "two lines"
                else:
                    kind = "point and line"
            histogram[kind, len(compatible), forced] += 1
    return [{"opposite_witness": kind, "witnesses": n,
             "forced_false_singletons": singles, "incidences_with_both_endpoints_false": pairs}
            for (kind, singles, pairs), n in sorted(histogram.items())]


if __name__ == "__main__":
    print(json.dumps(count(), indent=2))
