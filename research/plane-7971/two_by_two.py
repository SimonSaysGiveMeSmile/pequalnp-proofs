"""Price two exceptional free pairs on each of the two projective-plane wires."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
import json

from pair_bound import surviving_matching
from star_witnesses import LINES, ORDER, geometry
from support_bound import NONEDGES, input_bits
from two_extra_bounds import FIRST_EXTRA, SECOND_EXTRA, joint_terms, subsets, vertices
from operand_bound import can_fit


JOIN = {tuple(sorted((a, b))): l for l, points in enumerate(LINES) for a, b in combinations(points, 2)}
MEET = {(a, b): next(iter(LINES[a] & LINES[b])) for a, b in combinations(range(ORDER), 2)}
FRAME = next(f for f in combinations(range(ORDER), 4) if all(len(set(f) & line) < 3 for line in LINES))


def complete(values, dual, table):
    for a, b in combinations(sorted(values), 2):
        source = table[a, b]
        target = table[tuple(sorted((values[a], values[b])))]
        if source in dual and dual[source] != target:
            raise ValueError("Inconsistent frame extension")
        dual[source] = target


@cache
def symmetries():
    actions = []
    for target in permutations(range(ORDER), 4):
        if any(len(set(target) & line) >= 3 for line in LINES):
            continue
        points, lines = dict(zip(FRAME, target)), {}
        while len(points) < ORDER or len(lines) < ORDER:
            previous = len(points) + len(lines)
            complete(points, lines, JOIN)
            complete(lines, points, MEET)
            if len(points) + len(lines) == previous:
                raise ValueError("Frame did not generate the plane")
        if len(set(points.values())) != ORDER or len(set(lines.values())) != ORDER:
            raise ValueError("Frame extension was not bijective")
        if any({points[p] for p in LINES[l]} != LINES[lines[l]] for l in range(ORDER)):
            raise ValueError("Frame extension failed to preserve incidence")
        actions.append(tuple(points[i] for i in range(ORDER)) + tuple(ORDER + lines[i] for i in range(ORDER)))
    return actions


def image(action, exceptions):
    return tuple(sorted(tuple(sorted((action[a], action[b]))) for a, b in exceptions))


def minimal_terms(choices, problem):
    restricted = {m & problem for m in choices}
    maximal = [m for m in restricted if not any(m != n and m & n == m for n in restricted)]
    by_bit = {1 << i: [m for m in maximal if m >> i & 1] for i in vertices(problem)}

    @cache
    def price(needed):
        if not needed:
            return 0
        pivot = needed & -needed
        return 1 + min(price(needed & ~m) for m in by_bit[pivot])

    return price


def below_threshold(first, second, target=63):
    left_near, left = joint_terms(*first)
    right_near, right = joint_terms(*second)
    intersection = left_near & right_near
    size = intersection.bit_count()
    rank = surviving_matching(intersection)
    slots = [0] * (size + 1)
    for k in range(size + 1):
        d = 2 * max(1, (k + 3) // 4)
        slots[k] = min(52 - k + rank + 2*d - 1, 52 - k + d + 24)
    if min(slots) >= target:
        return target
    tag = FIRST_EXTRA | SECOND_EXTRA
    problem = intersection | tag
    left_count, right_count = minimal_terms(left, problem), minimal_terms(right, problem)
    lower = target
    for missing in subsets(intersection):
        k = missing.bit_count()
        if slots[k] >= lower:
            continue
        d = left_count(missing | tag) + right_count(missing | tag)
        bound = min(52 - k + surviving_matching(missing) + 2*d - 1, 52 - k + d + 24)
        if bound < lower and not can_fit(first, second, missing, lower - 1):
            continue
        lower = min(lower, bound)
    left_count.cache_clear()
    right_count.cache_clear()
    return lower


def count():
    families = set(combinations(NONEDGES, 2))
    hist = Counter()
    weak = []
    representatives = 0
    checked = 0
    while families:
        first = min(families)
        orbit = {image(action, first) for action in symmetries()}
        families.difference_update(orbit)
        representatives += 1
        eligible = [s for s in NONEDGES if all(not geometry(input_bits(s) | input_bits(t)) for t in first)]
        for second in combinations(eligible, 2):
            lower = below_threshold(first, second)
            hist[lower] += len(orbit)
            checked += 1
            if lower < 63 and len(weak) < 8:
                weak.append({"first": first, "second": second, "lower_bound": lower})
    return {"first_exception_orbits": representatives, "verified_label_permutations": len(symmetries()),
            "representative_configurations": checked, "labeled_configurations": sum(hist.values()),
            "bound_capped_at_63": dict(sorted(hist.items())), "sample_unresolved": weak}


if __name__ == "__main__":
    print(json.dumps(count(), indent=2))
