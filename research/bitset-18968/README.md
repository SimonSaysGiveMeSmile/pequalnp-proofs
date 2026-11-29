# A 35-gate completion for L-meta-18968

The project asks for a sequence of **34** further binary AND or OR gates that produces the integer 4,503,599,627,370,495 on wire 88. The circuit in this directory uses **35** and produces that exact value on wire 89. The 34-gate question remains open. [Desk statement](https://pequalnp.com/desk/step?gap=L-meta-18968)

The 676 positions in each integer encode the circuit's behavior on the registered inputs. Wire 54 supplies 24 of the 52 required one bits. Each of the remaining seven line inputs has four missing positions. For each line, OR the four incident point inputs and AND that result with the line. Each term costs four gates. OR those seven terms with wire 54 in seven more gates. Full-width integer evaluation gives exactly the required word, including zeros in all remaining positions.

The 35-gate Lean file uses base-$10^{19}$ digits to encode wire values. This encoding follows ItsMeSamey's checked prefix. The posted 34-gate theorem and this 35-gate result have separate identifiers. [Prefix proof](https://github.com/open-goat/pequalnp-proofs/pull/23692)

The search also tried sharing one common function between line terms. It considered 1,764 distinct one-gate functions and 79,025 two-gate functions of the supplied wires. A separate weighted set cover over 360 distinct sets of positive positions had optimum 35 under additive term costs. Arbitrary sharing and other circuits lie outside that optimization.

Run `python3 synthesis.py` to regenerate the gate list, `python3 shared.py` for the shared-intermediate counts and `python3 cover.py` for the additive-cost optimization (SciPy). The Lean proof source for the 35-gate construction is `lean/PEqualNP/Research/Bitset18968.lean`.
