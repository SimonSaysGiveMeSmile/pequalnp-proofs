"""Lower bounds when each output has exactly one admissible exceptional support."""

from collections import Counter
from functools import cache
from itertools import combinations
import json

from pair_bound import EDGE_ID, RECTANGLES, bits, subset_family, surviving_matching
from star_witnesses import EDGES, ORDER, geometry


def input_bits(pair):
    return (1 << pair[0]) | (1 << pair[1])


def kind(pair):
    if pair[1] < ORDER:
        return "points"
    return "lines" if pair[0] >= ORDER else "mixed"


NONEDGES = [e for e in combinations(range(2 * ORDER), 2) if geometry(input_bits(e))]


def masks(extra):
    if kind(extra) == "mixed":
        return RECTANGLES[extra[0], extra[1] - ORDER]
    # The incidence graph is bipartite. Adding an edge inside one part
    # cannot introduce any four-cycle using that edge.
    possible = set()
    for endpoint in extra:
        incident = [e for e in EDGES if endpoint in (e[0], ORDER + e[1])]
        possible.update(bits(s) for s in subset_family(incident))
    return possible


OPTIONS = {e: masks(e) for e in NONEDGES}
NEAR = {}
for extra, choices in OPTIONS.items():
    near = 0
    for choice in choices:
        near |= choice
    NEAR[extra] = near


@cache
def term_count(extra, missing):
    if not missing:
        return 0
    first = missing & -missing
    return 1 + min(term_count(extra, missing & ~mask) for mask in OPTIONS[extra] if mask & first)


def count():
    pairs = Counter()
    minimum = {}
    by_missing = {}
    for first, second in combinations(NONEDGES, 2):
        if geometry(input_bits(first) | input_bits(second)):
            continue
        shape = "/".join(sorted([kind(first), kind(second)]))
        pairs[shape] += 2
        intersection = NEAR[first] & NEAR[second]
        missing = intersection
        while True:
            dirty = max(1, term_count(first, missing)) + max(1, term_count(second, missing))
            k = missing.bit_count()
            clean = len(EDGE_ID) - k
            # A term reaching both outputs connects both roots in the final
            # OR graph. Without one, the two covers each need 13 different
            # terms because no term covers more than four true incidences.
            connected = clean + surviving_matching(missing) + 2 * dirty - 1
            if k == 4 and dirty == 2:
                # Exactly one exceptional term per wire would have to cover
                # all four missing true edges. Both terms are then stars at
                # the same center. Their distinct five-leaf ORs are extra
                # bottom gates. A third exceptional term also adds two gates.
                connected += 2
            disconnected = clean + dirty + 24
            lower = min(connected, disconnected)
            minimum[shape] = min(minimum.get(shape, lower), lower)
            by_missing[k] = min(by_missing.get(k, lower), lower)
            if not missing:
                break
            missing = (missing - 1) & intersection
    return {
        "possible_exceptional_supports_per_wire": len(NONEDGES),
        "compatible_ordered_pairs": sum(pairs.values()),
        "by_type": {s: {"ordered_pairs": pairs[s], "gate_lower_bound": minimum[s]}
                    for s in sorted(pairs)},
        "minimum_bound_by_omitted_incidences": dict(sorted(by_missing.items())),
        "overall_gate_lower_bound": min(minimum.values()),
    }


if __name__ == "__main__":
    print(json.dumps(count(), indent=2))
