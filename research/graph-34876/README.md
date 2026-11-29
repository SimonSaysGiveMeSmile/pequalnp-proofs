# Bounds for the eight-vertex graph in L-meta-34876

A monotone circuit with 16 gates computes the graph's edge function. Grouping the 15 edges into four complete bipartite graphs gives the following expression.

```text
(x3 AND (x0 OR x5))
OR ((x1 OR x2 OR x4) AND (x6 OR x7))
OR (x5 AND (x0 OR x2 OR x7))
OR ((x0 OR x1 OR x6) AND (x4 OR x7))
```

The lower bound uses the restriction `x2 = 0`. Relabel the target vertices by `[5,2,6,3,0,1,4,7]` and pin donor coordinate 6 to zero. The restricted function is `graphGoal 191` in shuzo's published proof. Lemma `low191` requires 13 binary gates even when complements are free. Flipping vertex 2 while vertex 5 is the only other active vertex changes the output. Lemma `lift_ok` therefore gives a 14-binary-gate lower bound for the original function. The Lean draft connects this bound to the project's physical gate semantics, including empty and single-input gates and out-of-range wires. [Published restriction checker and bound](https://github.com/open-goat/pequalnp-proofs/pull/57027)

When a circuit already has a signal combining vertex 2 with any other raw vertex, the same argument still requires 14 additional binary gates. For each of the four operations `a AND b`, `a OR b`, `a AND (NOT b)` and `(NOT a) AND b`, the source supplies two rows where vertex 2 changes the target and the extra signal stays fixed. There are 28 such cases. [Lean source](../../lean/PEqualNP/Research/Graph34876.lean)

A circuit with zero NOT gates serves as its own replacement. At 16 or more total gates the displayed construction supplies a replacement. A circuit with one NOT and at most 14 total gates violates the binary lower bound. The 15-gate case with one NOT remains open. The accompanying finite search establishes an optimum of 16 for an OR of bicliques with shared input disjunctions. It enumerated 138 bicliques and visited 69,184 partial covers at cap 15. The search permits intermediate disjunctions to be shared across all factors. Its proof scope is this circuit form. [Reproduce the finite search](rectangle_bound.py)

The Lean file is a research draft pending hosted verification. The branch's CI job builds the imported proof and the new file with the repository's pinned Lean toolchain.
