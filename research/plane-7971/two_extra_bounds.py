"""One wire accepts one exceptional pair and the other accepts two."""

from collections import Counter
from functools import cache, lru_cache
from itertools import combinations
import json

from pair_bound import EDGE_ID, surviving_matching
from star_witnesses import ORDER, geometry
from support_bound import NONEDGES, OPTIONS, NEAR, input_bits, term_count


WIDTH = 2 * ORDER
VERTICES = (1 << WIDTH) - 1
ALL_EDGES = (1 << len(EDGE_ID)) - 1
FIRST_EXTRA = ALL_EDGES + 1
SECOND_EXTRA = FIRST_EXTRA << 1
RAW_EDGES = {(p, l + ORDER): 1 << i for (p, l), i in EDGE_ID.items()}
ADJ = [0] * WIDTH
for a, b in RAW_EDGES:
    ADJ[a] |= 1 << b
    ADJ[b] |= 1 << a


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def common_neighbors(nodes, adj):
    result = VERTICES
    for i in vertices(nodes):
        result &= adj[i]
    return result


@lru_cache(maxsize=4096)
def joint_terms(first, second):
    adj = ADJ.copy()
    for a, b in (first, second):
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    choices = {m | FIRST_EXTRA for m in OPTIONS[first]}
    choices.update(m | SECOND_EXTRA for m in OPTIONS[second])
    for c, d in (second, second[::-1]):
        left = (1 << first[0]) | (1 << c)
        right = (1 << first[1]) | (1 << d)
        left_candidates = common_neighbors(right, adj)
        if left & right or left & ~left_candidates:
            continue
        for extra_left in subsets(left_candidates & ~left):
            final_left = left | extra_left
            right_candidates = common_neighbors(final_left, adj)
            for extra_right in subsets(right_candidates & ~right):
                covered = FIRST_EXTRA | SECOND_EXTRA
                for a in vertices(final_left):
                    for b in vertices(right | extra_right):
                        covered |= RAW_EDGES.get((min(a, b), max(a, b)), 0)
                choices.add(covered)
    near = 0
    for choice in choices:
        near |= choice & ALL_EDGES
    return near, choices


def orbit(pair):
    # Translation preserves the Singer differences; multiplication by three
    # permutes 0,1,3,9. The action preserves all geometric side conditions.
    return {tuple(sorted(ORDER * (x // ORDER) + (a * (x % ORDER) + b) % ORDER for x in pair))
            for a in (1, 3, 9) for b in range(ORDER)}


def price(single, left, right):
    near, choices = joint_terms(left, right)
    intersection = near & NEAR[single]
    problem = intersection | FIRST_EXTRA | SECOND_EXTRA
    relevant = {m & problem for m in choices}
    maximal = [m for m in relevant if not any(m != n and m & n == m for n in relevant)]
    by_bit = {1 << i: [m for m in maximal if m >> i & 1] for i in vertices(problem)}

    @cache
    def double_count(needed):
        if not needed:
            return 0
        pivot = needed & -needed
        return 1 + min(double_count(needed & ~m) for m in by_bit[pivot])

    lowest = 200
    for missing in subsets(intersection):
        single_terms = max(1, term_count(single, missing))
        dirty = single_terms + double_count(missing | FIRST_EXTRA | SECOND_EXTRA)
        k = missing.bit_count()
        clean = len(EDGE_ID) - k
        connected = clean + surviving_matching(missing) + 2 * dirty - 1
        # A singleton-exception term covering four true incidences must
        # use a five-leaf OR at one of the two exceptional endpoints.
        # The two possible leaf sets differ and a clean star has degree
        # at most four. A higher actual term count pays for the bonus.
        extra_inputs = min(2, max(0, k - 3 * single_terms))
        if k == 4 and dirty == 2:
            # Four common omitted edges in one term on the singleton side
            # form a star. Both terms have that center and need different
            # disjunctions with at least five leaves.
            extra_inputs = 2
        connected += extra_inputs
        disconnected = clean + dirty + 24
        lowest = min(lowest, connected, disconnected)
    double_count.cache_clear()
    return lowest


def count():
    seen = set()
    histogram = Counter()
    anchors = []
    for single in NONEDGES:
        if single in seen:
            continue
        group = orbit(single)
        seen.update(group)
        compatible = [s for s in NONEDGES if not geometry(input_bits(single) | input_bits(s))]
        local = Counter(price(single, a, b) for a, b in combinations(compatible, 2))
        for lower, cases in local.items():
            histogram[lower] += len(group) * cases
        anchors.append({"single": single, "orbit_size": len(group), "other_choices": sum(local.values()),
                        "lowest_bound": min(local)})
    return {"configurations": sum(histogram.values()), "counts_by_lower_bound": dict(sorted(histogram.items())),
            "lowest_bound": min(histogram), "representatives": anchors}


if __name__ == "__main__":
    print(json.dumps(count(), indent=2))
