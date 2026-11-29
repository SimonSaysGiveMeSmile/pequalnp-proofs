# Four-gate savings on the McGee graph

Every single-vertex deletion from the McGee graph leaves 33 edges with an explicit 13-vertex cover. The project's star-cover construction therefore computes each of the 24 restricted edge functions in at most 45 gates. A counterexample to L-meta-4906 on this graph would need an unrestricted circuit with at most 48 gates and a proof of its minimality. The graph is the smallest cubic graph of girth seven. [McGee, Figure 3](https://doi.org/10.4153/CMB-1960-018-1)

`Cubic4906.lean` lists the edges and one cover mask for each deleted vertex. It applies the project's `EdgeUpper.bld_edges` lemma and relates the deleted edge set to the original function with that vertex set to false. The last theorem derives the 48-gate upper limit on a possible counterexample.

Our maximum-independent-set search found size 10, giving a minimum vertex cover of size 14 and an unrestricted star construction of size 49. The eight minimum covers have 512 possible edge assignments to centers. In 288 assignments every center receives at least two edges, which lets the star circuit meet the row's input-read conditions. All 384 outputs of the bounded ABC search used 49 gates. The exact unrestricted circuit minimum remains open in this work.
