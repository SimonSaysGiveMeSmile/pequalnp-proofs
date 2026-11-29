"""Exact integer search for a 15-gate shared-OR biclique circuit for the assigned graph."""

from collections import Counter
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import re


source = Path(__file__).resolve().parents[2] / 'lean/PEqualNP/Research/Graph34876.lean'
endpoints = re.search(r'def endpoints : List Nat :=\s*\[([0-7,\s]+)\]', source.read_text())[1]
flat_edges = [int(item) for item in endpoints.split(',')]
edges = list(zip(flat_edges[::2], flat_edges[1::2]))
edge_ids = {edge: i for i, edge in enumerate(edges)}
vertices = range(1 + max(max(edge) for edge in edges))
subsets = range(1, 1 << len(vertices))

def sides(a, b):
    return {tuple(sorted((i, j))) for i in vertices if a >> i & 1 for j in vertices if b >> j & 1}

rects = []
for a, b in combinations(subsets, 2):
    if a & b:
        continue
    crossing = sides(a, b)
    if crossing <= edge_ids.keys():
        footprint = sum(1 << edge_ids[pair] for pair in crossing)
        factors = frozenset(s for s in (a, b) if s.bit_count() > 1)
        rects.append((footprint, factors))

by_edge = [tuple(i for i, (cover, _) in enumerate(rects) if cover >> e & 1) for e in range(len(edges))]
universe = (1 << len(edges)) - 1

@cache
def min_rects(left):
    if left == 0:
        return 0
    bit = (left & -left).bit_length() - 1
    return 1 + min(min_rects(left & ~rects[i][0]) for i in by_edge[bit])

@cache
def recipes(s):
    parts = [a for a in subsets if a != s and a & s == a]
    return tuple({frozenset(v for v in (a,b) if v.bit_count() > 1)
                  for a,b in combinations(parts, 2) if a | b == s})

@cache
def synthesizable(pending, budget):
    if not pending:
        return True
    if len(pending) > budget or max(s.bit_count() for s in pending) - 1 > budget:
        return False
    # Strict inclusion of gate operands ensures that a processed signal can
    # never be requested again when we expand targets in decreasing cardinality.
    s = max(pending, key=lambda v: (v.bit_count(),v))
    rest = pending - {s}
    return any(synthesizable(rest | inputs, budget - 1) for inputs in recipes(s))

visited = set()
leaves = Counter()
def search(left, chosen, mandatory):
    if chosen in visited:
        return False
    visited.add(chosen)
    possible_count = chosen.bit_count() + min_rects(left)
    remaining_or_budget = 16 - 2 * possible_count
    if len(mandatory) > remaining_or_budget:
        leaves['factor count or cover count exceeds budget'] += 1
        return False
    if not synthesizable(mandatory, remaining_or_budget):
        leaves['mandatory disjunctions exceed budget'] += 1
        return False
    if not left:
        return True
    # Every completion contains a rectangle covering this particular edge.
    pivot = min((e for e in range(len(edges)) if left >> e & 1), key=lambda e: len(by_edge[e]))
    return any(search(left & ~rects[i][0], chosen | 1 << i, mandatory | rects[i][1]) for i in by_edge[pivot])

fits = search(universe, 0, frozenset())
result = {'gate_cap':15,'fits':fits,'bicliques':len(rects),'distinct_partial_covers':len(visited),
          'or_subproblems':synthesizable.cache_info().currsize,'pruned':dict(leaves)}
print(json.dumps(result, indent=2))
