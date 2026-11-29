"""Price raw input disjunctions that cannot be supplied by any clean star."""

from functools import cache, lru_cache
from itertools import combinations

from pair_bound import ORDERED_EDGES, surviving_matching
from two_extra_bounds import ADJ, FIRST_EXTRA, SECOND_EXTRA, RAW_EDGES, common_neighbors, subsets, vertices


@lru_cache(maxsize=8192)
def rectangle_operands(extras):
    adj = ADJ.copy()
    weights = dict(RAW_EDGES)
    for edge, bit in zip(extras, (FIRST_EXTRA, SECOND_EXTRA)):
        a, b = edge
        adj[a] |= 1 << b
        adj[b] |= 1 << a
        weights[edge] = bit
    terms = set()
    for a, b in extras:
        for extra_left in subsets(adj[b] & ~(1 << a)):
            left = (1 << a) | extra_left
            possible = common_neighbors(left, adj)
            for extra_right in subsets(possible & ~(1 << b)):
                right = (1 << b) | extra_right
                covered = sum(weights[min(x, y), max(x, y)] for x in vertices(left) for y in vertices(right))
                terms.add((covered, min(left, right), max(left, right)))
    return terms


@cache
def splits(mask):
    proper = [s for s in subsets(mask) if s and s != mask]
    return [(a, b) for a, b in combinations(proper, 2) if a | b == mask]


def can_fit(first, second, missing, cap=62):
    clean = len(ORDERED_EDGES) - missing.bit_count()
    minimum_centers = surviving_matching(missing)
    bank = ADJ.copy()
    for i in vertices(missing):
        p, l = ORDERED_EDGES[i]
        l += 13
        bank[p] &= ~(1 << l)
        bank[l] &= ~(1 << p)

    @cache
    def free(mask):
        return mask.bit_count() == 1 or any(mask & ~n == 0 for n in bank)

    @cache
    def possible(roots, budget):
        if len(roots) > budget:
            return False
        if not roots:
            return True
        largest = max(roots, key=lambda x: (x.bit_count(), x))
        rest = roots - {largest}
        return any(possible(rest | frozenset(x for x in parts if not free(x)), budget - 1)
                   for parts in splits(largest))

    need = missing | FIRST_EXTRA | SECOND_EXTRA
    choices = []
    for extras in (first, second):
        by_cover = {}
        for cover, left, right in rectangle_operands(extras):
            cover &= need
            roots = frozenset(x for x in (left, right) if not free(x))
            by_cover.setdefault(cover, set()).add(roots)
        candidates = [(cover, r) for cover, family in by_cover.items() for r in family
                      if not any(other < r for other in family)]
        choices.append({1 << i: [(m, r) for m, r in candidates if m >> i & 1] for i in vertices(need)})

    @cache
    def remaining(side, demand):
        if not demand:
            return 0
        pivot = demand & -demand
        return 1 + min(remaining(side, demand & ~m) for m, _ in choices[side][pivot])

    @cache
    def search(a, b, selected, roots):
        total = selected + remaining(0, a) + remaining(1, b)
        without_operands = min(clean + minimum_centers + 2 * total - 1, clean + total + 24)
        if not possible(roots, cap - without_operands):
            return False
        if not (a or b):
            return True
        options = [(len(choices[side][1 << i]), side, 1 << i)
                   for side, demand in enumerate((a, b)) for i in vertices(demand)]
        _, side, pivot = min(options)
        for cover, required in choices[side][pivot]:
            if search(a if side else a & ~cover, b & ~cover if side else b,
                      selected + 1, roots | required):
                return True
        return False

    answer = search(need, need, 0, frozenset())
    search.cache_clear()
    remaining.cache_clear()
    possible.cache_clear()
    free.cache_clear()
    return answer
