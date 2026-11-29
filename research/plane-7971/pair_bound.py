"""Count gates for two unions of point-line rectangles, allowing shared wires."""

from collections import Counter
from functools import cache
from itertools import combinations
import json

from star_witnesses import EDGES, ORDER, matching


ORDERED_EDGES = sorted(EDGES)
EDGE_ID = {e: i for i, e in enumerate(ORDERED_EDGES)}
NONEDGES = sorted({(p, l) for p in range(ORDER) for l in range(ORDER)} - EDGES)


def subset_family(values):
    return [choice for size in range(len(values) + 1) for choice in combinations(values, size)]


def bits(edges):
    return sum(1 << EDGE_ID[e] for e in edges)


def rectangle_masks(extra):
    """Incidences covered by a rectangle containing this single false pair."""
    p, l = extra
    row = sorted(e for e in EDGES if e[0] == p)
    column = sorted(e for e in EDGES if e[1] == l)
    masks = {bits(s) for star in (row, column) for s in subset_family(star)}
    # If both sides have size at least two, any third point or line
    # would create a four-cycle among the true incidences.
    for first in row:
        for second in column:
            opposite = (second[0], first[1])
            if opposite in EDGES:
                masks.add(bits([first, second, opposite]))
    return masks


RECTANGLES = {e: rectangle_masks(e) for e in NONEDGES}
NEAR = {}
for extra, rectangles in RECTANGLES.items():
    possible = 0
    for rectangle in rectangles:
        possible |= rectangle
    NEAR[extra] = possible


@cache
def min_dirty(extra, missing):
    if not missing:
        return 0
    pivot = missing & -missing
    return 1 + min(min_dirty(extra, missing & ~mask)
                   for mask in RECTANGLES[extra] if mask & pivot)


@cache
def surviving_matching(excluded):
    keep = {e for i, e in enumerate(ORDERED_EDGES) if not (excluded >> i) & 1}
    witness = matching(keep)
    return len(witness)


def count():
    pair_shapes = Counter()
    meeting_cost = {}
    for first in NONEDGES:
        for second in NONEDGES:
            if (first[0], second[1]) not in EDGES and (second[0], first[1]) not in EDGES:
                continue
            intersection = NEAR[first] & NEAR[second]
            pair_shapes[intersection.bit_count(), surviving_matching(intersection)] += 1
            missing = intersection
            while True:
                # Each output has an accepted nonincidence, even when all
                # the true incidences can also be supplied by shared terms.
                d = max(1, min_dirty(first, missing)) + max(1, min_dirty(second, missing))
                k = missing.bit_count()
                meeting_cost[k] = min(meeting_cost.get(k, d), d)
                if not missing:
                    break
                missing = (missing - 1) & intersection
    min_matching = min(size for _, size in pair_shapes)
    return {
        "ordered_pairs": sum(pair_shapes.values()),
        "distinct_intersections": surviving_matching.cache_info().currsize,
        "pair_shapes": [{"intersection_size": k, "matching_size": m, "pairs": s}
                        for (k, m), s in sorted(pair_shapes.items())],
        "gate_bounds": [{"missing_from_clean_terms": k, "minimum_dirty_terms": d,
                         "total_at_least": len(EDGES) - k + min_matching + 2 * d - 2}
                        for k, d in sorted(meeting_cost.items())],
    }


if __name__ == "__main__":
    print(json.dumps(count(), indent=2))
