"""Gate counting for one output with one exceptional mixed pair in PG(2,3)."""

from collections import Counter
from functools import cache
from itertools import combinations
import json

from pair_bound import EDGE_ID, ORDERED_EDGES, bits, subset_family, surviving_matching
from star_witnesses import EDGES, LINES, ORDER


def subsets(mask):
    value = mask
    while value:
        yield value
        value = (value - 1) & mask


@cache
def recipes(mask):
    parts = list(subsets(mask))[1:]
    return [(a, b) for a, b in combinations(parts, 2) if a | b == mask]


@cache
def or_cost(free, pending):
    if not pending:
        return 0
    largest = max(pending, key=lambda v: (v.bit_count(), v))
    rest = pending - {largest}
    return 1 + min(or_cost(free, rest | frozenset(v for v in (a, b) if not free >> v & 1))
                   for a, b in recipes(largest))


def free_operand_masks(labels, clean, points):
    free = sum(1 << (1 << i) for i in range(len(labels)))
    for center in range(ORDER):
        neighbors = sum(1 << i for i, v in enumerate(labels)
                        if ((v, center) if points else (center, v)) in clean)
        for mask in subsets(neighbors):
            free |= 1 << mask
    return free


def geometry(extra):
    p, l = extra
    xs = [p, *sorted(x for x, m in EDGES if m == l)]
    ys = [l, *sorted(m for x, m in EDGES if x == p)]
    rectangles = set()

    def add(left, right):
        cover = bits({(x, y) for x in left for y in right if (x, y) in EDGES})
        a = sum(1 << xs.index(x) for x in left)
        b = sum(1 << ys.index(y) for y in right)
        rectangles.add((cover, a, b))

    for subset in subset_family(xs[1:]):
        add([p, *subset], [l])
    for subset in subset_family(ys[1:]):
        add([p], [l, *subset])
    for x in xs[1:]:
        for y in ys[1:]:
            if (x, y) in EDGES:
                add([p, x], [l, y])
    return xs, ys, sorted(rectangles)


def price(extra, target):
    xs, ys, rectangles = geometry(extra)
    near = 0
    for cover, _, _ in rectangles:
        near |= cover
    coverers = {bit: [j for j, (cover, _, _) in enumerate(rectangles) if cover & bit]
                for bit in (1 << v for v in range(len(EDGES))) if bit & near}

    @cache
    def dirty_count(missing):
        if not missing:
            return 0
        pivot = missing & -missing
        return 1 + min(dirty_count(missing & ~rectangles[j][0]) for j in coverers[pivot])

    weakest = target
    unresolved = []
    examined = 0
    for missing in [0, *subsets(near)]:
        base = len(EDGES) - missing.bit_count() + surviving_matching(missing) - 1
        if base + 2 * max(1, dirty_count(missing)) >= target:
            continue
        clean = {e for e, i in EDGE_ID.items() if not missing >> i & 1}
        left_free = free_operand_masks(xs, clean, True)
        right_free = free_operand_masks(ys, clean, False)
        visited = set()
        local = target
        local_witness = None

        def search(rem, selected, left_roots, right_roots):
            nonlocal local, local_witness, examined
            if selected in visited:
                return
            visited.add(selected)
            terms = selected.bit_count()
            floor = base + 2 * (terms + dirty_count(rem))
            if floor >= local:
                return
            additional = or_cost(left_free, left_roots) + or_cost(right_free, right_roots)
            if floor + additional >= local:
                return
            if not rem:
                examined += 1
                local = floor + additional
                local_witness = [r for i, r in enumerate(rectangles) if selected >> i & 1]
                return
            pivot = min((b for b in coverers if b & rem), key=lambda b: len(coverers[b]))
            for j in coverers[pivot]:
                cover, a, b = rectangles[j]
                more_left = left_roots if left_free >> a & 1 else left_roots | {a}
                more_right = right_roots if right_free >> b & 1 else right_roots | {b}
                search(rem & ~cover, selected | 1 << j, more_left, more_right)

        search(missing, 0, frozenset(), frozenset())
        if local < target:
            weakest = min(weakest, local)
            unresolved.append({"missing_edges": [e for i, e in enumerate(ORDERED_EDGES) if missing >> i & 1],
                               "lower_bound": local, "rectangles": local_witness})
    hist = Counter(x["lower_bound"] for x in unresolved)
    return {"extra": extra, "target": target, "lower_bound": weakest, "exceptional_rectangles": len(rectangles),
            "possible_omitted_edges": near.bit_count(), "counts_below_target": dict(sorted(hist.items())),
            "first_configurations_below_target": unresolved[:3], "improving_leaves": examined}


def mixed_construction(p, line):
    """Share a two-line disjunction between two point stars."""
    other = min(LINES[line])
    common = next(l for l in range(ORDER) if p in LINES[l] and other in LINES[l])
    gates = []

    def combine(op, a, b):
        gates.append([op, a, b])
        return 2 * ORDER + len(gates) - 1

    def disjoin(values):
        result, *rest = values
        for x in rest:
            result = combine("or", result, x)
        return result

    shared = combine("or", ORDER + line, ORDER + common)
    terms = []
    for x in range(ORDER):
        incident = {l for l in range(ORDER) if x in LINES[l]}
        if x == p:
            incident.add(line)
        if x in (p, other):
            leaves = [shared] + [ORDER + l for l in sorted(incident - {line, common})]
        else:
            leaves = [ORDER + l for l in sorted(incident)]
        terms.append(combine("and", x, disjoin(leaves)))
    output = disjoin(terms)
    return {"extra": [p, line], "gate_count": len(gates), "output_wire": output, "gates": gates}


if __name__ == "__main__":
    # Translations and multipliers 1, 3, 9 act on both labels. These
    # representatives cover the 117 nonincident point-line pairs.
    print(json.dumps({"bounds": [price((0, l), 65) for l in (1, 2, 7)],
                      "construction": mixed_construction(0, 1)}, indent=2))
