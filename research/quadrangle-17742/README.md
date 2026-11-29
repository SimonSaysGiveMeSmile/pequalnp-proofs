# Common incident choices for two quadrangles

L-meta-17742 asks for seven gate erasures that preserve two circuit outputs after restricting one point input and one incident line input to false. The choice must also obey restrictions imposed by two quadrangles in the projective plane of order three. [Desk statement](https://pequalnp.com/desk/step?gap=L-meta-17742)

For quadrangles Q and R, a point and line are compatible when the point lies on the line, belongs to neither quadrangle, and the line meets both quadrangles. Every pair admits at least six compatible choices. The bound is attained by the quadrangles {0, 1, 2, 5} and {3, 6, 7, 11}. The Lean source represents the 52 incident choices as bits, enumerates the 234 quadrangles, and relates the certificate to the project's definitions. Its last theorem reduces the desk conclusion to a sufficient condition that at most five of the 52 choices fail to support seven shared erasures.

The independent numerical enumeration covers all 27,261 unordered pairs of distinct quadrangles. On the 64-gate reference circuit, 48 incident choices permit eight explicit erasures and the remaining four permit five by the simplifications used here. Each of the 9,720 ordered quadrangle pairs accepted on the two respective outputs has a compatible choice permitting eight. The posted theorem quantifies over circuits with fewer than 63 gates and additional hypotheses. Its general erasure claim remains open. [Reference circuit](https://github.com/SimonSaysGiveMeSmile/pequalnp-proofs/blob/aeb7d0985703be4810b9ae91a4a3359e4d1a4fd1/research/plane-7971/circuit.json)

Run `python3 erase.py` for the schedules and `python3 geometry_source.py` for the Lean source. The corresponding module is `PEqualNP.Research.Quadrangle17742`.
