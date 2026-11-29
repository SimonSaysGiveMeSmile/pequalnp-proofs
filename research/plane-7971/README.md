# Two wires for the order-three projective plane

L-meta-7971 asks whether **63 gates are necessary** for a pair of wires with prescribed behavior on point-line incidences and small free sets. The explicit circuit here satisfies all the hypotheses with **64 gates**. The minimum over arbitrary allowed circuits remains open. [Posted step](https://pequalnp.com/desk/step?gap=L-meta-7971)

## Construction

Number the 13 points and 13 lines as in the native Lean statement. Line $l$ contains the four points at offsets 0, 1, 3 and 9 modulo 13. Reserve line 0. For each of the other twelve lines, OR its four point bits, then AND the result with its line bit. OR these twelve signals to get a common wire $F$. This costs 48 gates for the line terms and 11 gates to combine them.

The first output is $F$ OR the disjunction of the four point bits on line 0. The second output is $F$ OR the line-0 bit. These additions cost five gates. Every gate reads earlier wires, and every AND reads a raw line bit and a disjunction of raw point bits. The output wires are 88 and 89.

Both outputs accept all 52 incidences. If the union of two small supports is free of incidences, $F$ is false on each support. For the two outputs to accept simultaneously, the first support would then contain a point on line 0 and the second support would contain line 0 itself. Their union would contain an incidence. Each output individually accepts a free singleton, witnessed by point 0 and line 0 respectively.

The circuit file lists every gate in evaluation order. The accompanying program enumerates the 300 admissible supports of size at most two. The first wire accepts 82 of these and the second accepts 22. No pair of accepted supports has an admissible union.

## Minimum in a family of constructions

Choose nonempty sets of points $P$ and lines $L$ such that every point in $P$ lies on every line in $L$. Construct the common wire from stars covering the incidences outside $P\times L$. Each star is built as one center ANDed with a disjunction of its assigned leaves. Give each output a final OR with its own disjunction of the points in $P$ or the lines in $L$.

If $e$ incidences remain and they are assigned to $t$ stars, the stars use $e$ gates and their common disjunction uses $t-1$. Every matching of size $m$ needs at least $m$ star centers. For every rectangle in the table, the program constructs a matching equal in size to the smaller set of nonisolated points or nonisolated lines. Using that whole side as centers attains the bound. Two distinct points lie together on exactly one line, so every allowed rectangle has a singleton side.

| Incidences in the chosen rectangle | Rectangle choices | Minimum common stars | Minimum total gates |
| ---: | ---: | ---: | ---: |
| 1 | 52 | 13 | 65 |
| 2 | 156 | 13 | 65 |
| 3 | 104 | 13 | 65 |
| 4 | 26 | 12 | 64 |

## A structural consequence

Both output wires have indices below $26+C.\mathrm{size}$. An out-of-range read returns false, whereas both wires accept the incidence of point 0 with line 0. Both indices are at least 26 because the two valid input pairs $(0,0)$ and $(1,1)$ have disjoint raw supports. The wires are distinct because feeding the first wire's small free witness to both copies of the same wire would violate rejection. More generally, any wire whose truth implies both outputs must reject every admissible small support.

The Lean source gives these arguments and supplies the wire-index premise of the fourth public reduction. Its remaining premise is the lower bound with the two output indices in increasing order. The source uses the wire-length and out-of-range lemmas from k-sandhu and the ordered reduction from PR 38427. Hosted Lean verification is pending. [Circuit lemmas](https://github.com/open-goat/pequalnp-proofs/pull/12958) · [Ordered reduction](https://github.com/open-goat/pequalnp-proofs/pull/38427)

Run `python3 star_witnesses.py` to regenerate the gate list, matching and counts in `circuit.json`.
