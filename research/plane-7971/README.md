# Two wires for the order-three projective plane

L-meta-7971 asks whether **63 gates are necessary** for a pair of wires with prescribed behavior on point-line incidences and small free sets. The explicit circuit here satisfies all the hypotheses with **64 gates**. The minimum over arbitrary allowed circuits remains open. [Posted step](https://pequalnp.com/desk/step?gap=L-meta-7971)

## Construction

Number the 13 points and 13 lines as in the native Lean statement. Line $l$ contains the four points at offsets 0, 1, 3 and 9 modulo 13. Reserve line 0. For each of the other twelve lines, OR its four point bits, then AND the result with its line bit. OR these twelve signals to get a common wire $F$. This costs 48 gates for the line terms and 11 gates to combine them.

The first output is $F$ OR the disjunction of the four point bits on line 0. The second output is $F$ OR the line-0 bit. These additions cost five gates. Every gate reads earlier wires, and every AND reads a raw line bit and a disjunction of raw point bits. The output wires are 88 and 89.

Both outputs accept all 52 incidences. If the union of two small supports is free of incidences, $F$ is false on each support. For the two outputs to accept simultaneously, the first support would then contain a point on line 0 and the second support would contain line 0 itself. Their union would contain an incidence. Each output individually accepts a free singleton, witnessed by point 0 and line 0 respectively.

The circuit file lists every gate in evaluation order. The accompanying program enumerates the 300 admissible supports of size at most two. The first wire accepts 82 of these and the second accepts 22. No pair of accepted supports has an admissible union.

The file `bypass.cpp` explores replacements of one or two gates in this circuit by earlier wires. It evaluates the 52 incidences first, then checks the small-support conditions. Of 6,564,080 replacements, 6,435 preserved all incidence acceptances and zero preserved the full small-support conditions. This search covers only those replacements of the displayed circuit. Compile the source with a C++20 compiler and feed it the gate count and the two output indices on the first line, followed by one line per gate containing the AND flag (1 for AND, 0 for OR) and its two input indices. The totals are in `bypass-search.jsonl`.

## Minimum in a family of constructions

Choose nonempty sets of points $P$ and lines $L$ such that every point in $P$ lies on every line in $L$. Construct the common wire from stars covering the incidences outside $P\times L$. Each star is built as one center ANDed with a disjunction of its assigned leaves. Give each output a final OR with its own disjunction of the points in $P$ or the lines in $L$.

If $e$ incidences remain and they are assigned to $t$ stars, the stars use $e$ gates and their common disjunction uses $t-1$. Every matching of size $m$ needs at least $m$ star centers. For every rectangle in the table, the program constructs a matching equal in size to the smaller set of nonisolated points or nonisolated lines. Using that whole side as centers attains the bound. Two distinct points lie together on exactly one line, so every allowed rectangle has a singleton side.

| Incidences in the chosen rectangle | Rectangle choices | Minimum common stars | Minimum total gates |
| ---: | ---: | ---: | ---: |
| 1 | 52 | 13 | 65 |
| 2 | 156 | 13 | 65 |
| 3 | 104 | 13 | 65 |
| 4 | 26 | 12 | 64 |

## A 65-gate lower bound for outputs with one extra point-line pair each

Consider circuits that first form disjunctions of point bits and disjunctions of line bits. Each middle AND takes one of each and represents a rectangle of point-line pairs. The two outputs are disjunctions of these terms. Disjunctions and terms may be shared. Suppose that on two-bit point-line inputs each output accepts all 52 incidences and exactly one extra nonincident pair. Every such circuit satisfying the rejection hypothesis has **at least 65 gates**.

Write the two extra pairs as $(p,l)$ and $(q,m)$. Rejection requires $p$ on $m$ or $q$ on $l$. Otherwise their union is admissible and both wires accept. There are 7,020 ordered choices satisfying this condition.

Call a rectangle clean when every pair it contains is an incidence. The absence of four-cycles makes every nonempty clean rectangle a star. A rectangle containing the extra pair of an output can consist of part of its row, part of its column, or a two-by-two square with three real incidences. Larger rectangles with both sides of size at least two would already contain a four-cycle of incidences. These possibilities exhaust the rectangles that can feed the output.

Let $H$ consist of the incidences missed by all clean terms, and let $k$ be its size. A member of $H$ must be covered by a rectangle containing the extra pair on each output. Intersecting the two sets of incidences those rectangles can cover gives three candidates in 5,616 cases and six candidates in 1,404 cases. In each configuration a 13-edge matching survives even after removing the entire intersection. The clean stars therefore have at least 13 distinct centers.

If $d$ is the total number of middle terms containing an extra pair and $c$ is the number of clean middle terms used, three counts give the bound.

- The clean ANDs and their input OR gates together cost at least $52-k$. For one center, $r$ AND terms with $t$ distinct leaves require at least $t-r$ OR gates to supply their leaf operands. Across different centers, a useful OR with two distinct leaves cannot be shared since two centers have at most one common neighbor. Redundant singleton signals can be contracted for this count. Summing over centers charges every clean incidence at least once.
- The $d$ other AND gates are distinct. A term containing either extra pair cannot feed the other output because the extras differ.
- The OR gates above the middle terms number at least $c+d-2$. Starting at two output roots, each binary OR can increase the number of distinct reachable leaves by at most one. There are $c+d$ distinct term outputs to reach.

Together these give at least $52-k+13+2d-2$ gates. For each ordered choice, the program enumerates all subsets $H$ of the common candidate set. A small set-cover recurrence gives the fewest rectangles containing each extra pair that cover $H$ on that output. At least one such term is required even for empty $H$.

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum $d$ over compatible choices | 2 | 2 | 2 | 3 | 4 | 4 | 4 |
| Gates required | 67 | 66 | 65 | 66 | 67 | 66 | 65 |

Run `python3 pair_bound.py` to reproduce the matching counts and this table from the incidence relation.

## One admissible exceptional support on each wire

The counting argument extends to physical circuits in the posted statement if **each output accepts exactly one admissible support of size at most two**. Such circuits require **at least 65 gates**. Consequently a circuit with at most 62 gates satisfying the hypotheses would have to accept two or more such supports on at least one output.

An exceptional support must be a pair. If an output accepted the empty set or a singleton, monotonicity would give multiple admissible supports: for a singleton, add another vertex of the same kind. After discarding unused gates and simplifying constants and unary gates, each live AND therefore combines disjunctions on two disjoint sets of raw variables. An input shared between the disjunctions would make a singleton accepted. The hypothesis forbidding nested ANDs makes every path above such a term an OR path. An OR of raw bits cannot reach the output directly, since that too would accept a singleton. These observations give disjunctions of complete bipartite terms on the 26 raw vertices, even when a term uses both kinds of vertex on one side.

There are 273 admissible exceptional pairs. For ordered pairs of them the rejection condition permits exactly 46,176 choices. The enumeration applies the posted admissibility conditions to their union, including collinearity of three points, concurrency of three lines, and the bound on the number of lines. The two exceptions are distinct. When an exception joins two points or two lines, adding its edge to the incidence graph cannot form a four-cycle through it: the other three edges alternate between points and lines. Any term containing that exception is therefore a star. Every term in all six type combinations covers at most four true incidences.

Two refinements of the gate count apply. If some middle term feeds both outputs, the two output roots belong to the same connected graph of final OR gates. Those gates now number at least $c+d-1$. If no term feeds both outputs, each output needs at least 13 of its own terms to cover the 52 incidences. The two covers then have at least 26 terms altogether.

There is one further charge when four true incidences are missing from the clean terms. If two exceptional terms suffice, one per output, both cover all four incidences. They must be stars with the same center. Each needs a disjunction of the four true neighbors and its exceptional neighbor. The two five-input disjunctions are distinct and exceed the degree of any clean star, so their root gates have not been counted among the clean input ORs. A third exceptional term supplies at least the same two-gate increase in the connected count.

| Types of the two exceptional pairs | Compatible ordered choices | Gates required |
| --- | ---: | ---: |
| Two points / two points | 3,198 | 65 |
| Two lines / two lines | 4,602 | 65 |
| Two points / two lines | 9,828 | 67 |
| Two points / point and line | 10,764 | 65 |
| Two lines / point and line | 10,764 | 65 |
| Point and line / point and line | 7,020 | 66 |

Run `python3 support_bound.py` to reproduce the counts and lower bounds. The circuit with 64 gates accepts multiple admissible small supports on each output. Cases with several accepted supports are the part of the general lower bound still to resolve.

## An exact cost for one output

The existence of **one** output accepting exactly one admissible support of size at most two already forces **64 gates**, with unrestricted behavior on the other output. The exact single-output cost is 64 when the extra support is a nonincident point-line pair, and 65 when it is two points or two lines. Thus a counterexample to the posted 63-gate lower bound must accept at least two admissible small supports on **each** wire.

With no nested ANDs, every true output has a true support of size at most two. If exactly one of the admissible small supports is true, the output computes the edge function of the incidence graph with exactly one extra edge. A pair of two points or two lines leaves the graph four-cycle-free. Every middle term is a star. The 53 edges and the plane's 13-edge perfect matching give at least $53+13-1=65$ gates by the star-center count. Stars centered at all points, or all lines respectively, achieve 65 by assigning the extra edge to one of its endpoints.

For a mixed extra $(p,l)$ there are 35 possible rectangles containing it. They touch 12 true incidences. The program chooses the set $H$ of incidences requiring those rectangles, gives the clean part its matching lower bound, then enumerates covers of $H$ by exceptional rectangles. The extra point-side OR operands use only the five points consisting of $p$ and the four points of $l$. On the line side they use only $l$ and the four lines through $p$.

For each side, the program supplies all raw inputs and every subset already coverable by a clean star as free operands. This deliberately gives the construction the benefit of all possible reuse from clean stars. Every remaining OR needed on either side is an additional gate. The two sets of gate charges are disjoint because one uses only points and one uses only lines. To compute their minimum, expand a largest required disjunction into two proper subsets with that union. Process the distinct remaining requirements together, so intermediate OR gates may be shared.

Translation of labels and multiplication by three preserve the Singer plane. These operations reduce all 117 mixed exceptions to three representatives. All 4,096 choices of $H$ per representative give at least 64 gates. The bound reaches 64 only when $H$ is the entire true star at $p$ or the entire true star at $l$.

For the matching construction, pick a point $r$ on $l$. The line $m$ through $p$ and $r$ differs from $l$. Form the OR of the line bits $l,m$ once and use it for both point stars $p,r$. The star at $p$ receives the extra line $l$. The stars now cost 52 gates in all, with 12 final OR gates. The complete list for point 0 and line 1 is in `single-output.json`. Run `python3 single_output.py` to reproduce the bounds and gate list.

An independent two-output enumeration also treats the case where one output has one exceptional support and the other has two. It allows terms on the latter output to contain both of its exceptions. The seven orbits of the single exception give 100,474 representative configurations, or 3,918,486 labeled choices with the other two exceptions unordered. All give at least 64 gates. Run `python3 two_extra_bounds.py` to reproduce the distribution.

## Two exceptional supports on each output

If each output accepts exactly two admissible supports of size at most two, the circuit needs **at least 63 gates**. An accepted singleton would yield more than two admissible supports by monotonicity, so the exceptions are pairs. Each pair accepted by one output must have an inadmissible union with each pair accepted by the other. There are **211,232,736** compatible labeled configurations, keeping the two outputs ordered and each output's exceptions unordered.

To count the configurations, extend an ordered quadrangle of points by repeatedly joining two points and meeting two lines. The program checks that each of the 5,616 resulting maps is bijective and preserves the incidence relation. There are 37 orbits for the exceptions on the first output and 225,952 representative configurations after choosing the exceptions on the second.

Every useful middle AND is a rectangle in the graph obtained by adjoining the two exceptional pairs of its output to the incidence graph. A rectangle contains at most four true incidences. For a star this follows from the plane's degree. A two-by-three rectangle containing five true pairs would contain a true four-cycle. With at most two exceptional pairs, every two-by-four rectangle contains a true four-cycle, as does every three-by-three rectangle. These observations cover every larger shape.

Write $H$ for the $k$ incidences missed by all clean middle terms, $m$ for the size of a matching of the remaining incidences, and $d$ for the number of exceptional middle terms. The connected-output count gives $52-k+m+2d-1$. If the outputs share no middle term, each needs at least 13 terms to cover the 52 incidences, giving $52-k+d+24$. For each proposed $H$, a set-cover recurrence lower-bounds $d$ on both outputs.

The remaining charge concerns the raw input disjunctions feeding the exceptional ANDs. Give the circuit every singleton and every subset of every clean star's remaining neighborhood for free. Any additional disjunction needs a separate input OR. Enumerate all rectangles containing either exception, with their actual two operands. Expand a largest required operand into two proper subsets with that union, retaining all other required operands so both outputs can share intermediate ORs. Even with the free signals, every feasible choice costs at least 63 gates. Run `python3 two_by_two.py` for the enumeration and `two-by-two.json` for its recorded totals.

Consequently, any circuit of size 62 or below meeting the posted conditions would need at least two admissible small supports on each output and at least three on one of them.

## What every output must do on individual inputs

Fix an accepted admissible support on one wire. Every singleton that forms an admissible union with it must be rejected by the other wire. Any incidence joining two such singletons must still be accepted by that other wire. Counting all 300 possible opposite supports gives these lower bounds.

| Opposite witness | Number of witnesses | Singletons forced false | Accepted incidences with both endpoints individually false |
| --- | ---: | ---: | ---: |
| Empty | 1 | 26 | 52 |
| One point or one line | 26 | 22 | 36 |
| One nonincident point and line | 117 | 18 | 24 |
| Two points or two lines | 156 | 17 | 18 |

Thus **both** output cones must contain an AND gate. A disjunction of raw bits cannot be true on a pair with both endpoints individually false. The outputs also have private witnesses by the rejection hypothesis. If either wire were used to compute the other, a downstream AND would nest above the first one's AND. An OR-only path would carry the first wire's private witness to the other output. This rules out both dependency directions. In particular, the whole circuit needs at least one gate beyond the gates in either individual output cone. Run `python3 private_pairs.py` to reproduce the table.

## A structural consequence

Both output wires have indices below $26+C.\mathrm{size}$. An out-of-range read returns false, whereas both wires accept the incidence of point 0 with line 0. Both indices are at least 26 because the two valid input pairs $(0,0)$ and $(1,1)$ have disjoint raw supports. The wires are distinct because feeding the first wire's small free witness to both copies of the same wire would violate rejection. More generally, any wire whose truth implies both outputs must reject every admissible small support.

The Lean source gives these arguments and supplies the wire-index premise of the fourth public reduction. Its remaining premise is the lower bound with the two output indices in increasing order. The source uses the wire-length and out-of-range lemmas from k-sandhu and the ordered reduction from PR 38427. Hosted Lean verification is pending. [Circuit lemmas](https://github.com/open-goat/pequalnp-proofs/pull/12958) · [Ordered reduction](https://github.com/open-goat/pequalnp-proofs/pull/38427)

Run `python3 star_witnesses.py` to regenerate the gate list, matching and counts in `circuit.json`.
