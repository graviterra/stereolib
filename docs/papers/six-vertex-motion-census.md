# Straight-edge embeddings of all 156 simple six-vertex graphs

In three-dimensional space, suppose every edge stays a single straight segment throughout a motion. Lengths and angles can vary, all vertices stay distinct, and edges meet only at shared ends. Across **all 156 abstract graph types** on six vertices, the [complete census](data/six-vertex-motion/census.tsv) contains **399 configurations** when every graph automorphism is permitted. Of those, 171 can reach their own mirror and 228 form 114 mirror pairs. This includes disconnected graphs and mathematical examples with degree-five vertices.

The 112 connected graph types contribute 354 configurations. The 73 connected cyclic graphs with maximum degree four contribute 207, comprising 79 self-mirror configurations and 64 mirror pairs. These are counts of straight-edge embeddings. Bond order, fixed bond lengths, local stereochemical constraints, energetics and chemical feasibility are outside this census.

| Graph | Fixed vertex identities | Allowing graph automorphisms | Self-mirror after automorphisms | Mirror pairs after automorphisms |
|---|---:|---:|---:|---:|
| Six-cycle | 5 | 3 | 1 | 1 |
| Two disjoint triangles | 3 | 2 | 2 | 0 |
| Triangular prism | 15 | 5 | 1 | 2 |
| Complete bipartite graph K₃,₃ | 26 | 3 | 1 | 1 |
| Octahedron | 73 | 7 | 1 | 3 |
| K₆ with one edge deleted | 158 | 6 | 2 | 2 |
| K₆ | 260 | 3 | 1 | 1 |

“Fixed vertex identities” means one fixed labelled instance per graph type. Summing that column over the 156 types gives 1,506. Different assignments of names to an isomorphic abstract graph are not counted as additional graph types. The TSV gives both mirror decompositions, graph6 encodings, degree sequences, edge counts, connectivity and automorphism group sizes.

## Historical comparison, including one disagreement

[E. N. Glushak, *Linear embeddings of graphs with six vertices* (2008)](https://www.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=9227&wshow=paper) treats precisely the fixed-vertex question, calling the motion rigid isotopy. It gives exact answers for many sparse graphs and lower bounds for several dense ones. For K₆ the published lower bound 260 is attained. For K₆ minus one edge the published lower bound 148 is exceeded by ten. For the triangular prism, Harary's seventh nine-edge graph, the published lower bound is 13 and the calculation gives 15.

We compared every row of the paper with the [machine-readable cross-reference](data/six-vertex-motion/glushak-2008.tsv). All **95** published exact counts agree, including the hexagon case Glushak attributes to Calvo. Of **51** stated lower bounds, 31 equal the calculated counts, 19 are strictly smaller, and one is inconsistent with the calculation. For the remaining ten graphs the note excludes them from its general exact assertion and gives no individual numerical result.

The exceptional row is **Harary's third twelve-edge graph**. It is K₅ with an extra vertex joined to two vertices of the clique, equivalently K₆ with three edges incident to one vertex deleted. Its canonical graph6 code in this table is `EJ~w`. Item (m) in Glushak's [English publication](https://www.mathnet.ru/links/7437846a519f593567f379fb4b7da624/rm9227_eng.pdf) states a lower bound of 30. The [original Russian paper, p. 178, item н](https://www.mathnet.ru/links/96b84e907e4c384c2bd50b1b796ebef7/rm9227.pdf#page=2) explicitly gives the same bound for G₃(12). The finite component calculation gives **28**. Fourteen labelled mirror pairs account for all 28 components.

Three checks identify the graph in that comparison.

1. [Frank Harary, *Graph Theory* (1969)](https://www.routledge.com/Graph-Theory/Harary/p/book/9780201410334), Appendix 1, printed page 224, column with 12 edges, draws graph **3** with one vertex of degree two and the remaining five forming a clique. We examined the [scan listed by Acharya Prafulla Chandra College](https://drive.google.com/file/d/1dp0IX_WHbMR3eCeuo13J8llxA03CWiWs/view).
2. [Clancy, Haythorpe and Newcombe, Appendix A.1, Figure 29](https://ajc.maths.uq.edu.au/pdf/78/ajc_v78_p209.pdf#page=61) use Harary's ordering. Their figure 150 gives the same graph. The replay can read all 156 vector drawings directly and recover every graph6 code in the cross-reference.
3. [Daniel E. Nemzer, *Characterization of Line Graphs* (1977), Table A.2](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=osu1487064731703737&disposition=inline#page=160), independently identifies graphs by Harary's index. Its adjacency spectrum for (6,12,3) contains the eigenvalue −1 three times. The replay computes its multiplicity exactly for all five twelve-edge graphs. Only `EJ~w` has that multiplicity.

A [transcription of Glushak's 2008 dissertation abstract](https://fizmathim.com/lineynye-vlozheniya-grafov-v-trehmernoe-evklidovo-prostranstvo) gives a lower bound of **28** for the entry labelled (12,3) in its table preceding Theorem A.3. The abstract numbers its diagrams separately and its transcribed text lacks the drawings needed to verify that identification directly. We did not find a formal correction to the journal article. The numerical discrepancy does not establish how it arose, or a priority claim for the census.

## Reproduction

The [main proof](six-vertex-ring-motion.md) explains why the six-point order types and permitted transitions compute path components. The [census replay](../../validation/ring-chronology/check_six_vertex_graph_census.py) separately enumerates all 32,768 possible six-vertex edge sets, with orbit–stabilizer checks across all 720 vertex permutations. For each representative it forms the orbits of its labelled components under just the graph automorphisms. Spatial reflection negates all fifteen signed volumes. The replay verifies that the induced mirror operation on orbits is an involution.

Run with the same Python dependencies as the six-vertex reader. The ordinary replay requires no network or PDF. To independently reproduce the historical graph mapping, save the Clancy et al. PDF and supply its path with Poppler's `pdftocairo` installed.

```sh
python3 validation/ring-chronology/check_six_vertex_graph_census.py
python3 validation/ring-chronology/check_six_vertex_graph_census.py --figure-pdf clancy.pdf
```

For the disputed row there are also two complementary checks. The [invariant witnesses](../../validation/ring-chronology/check_six_vertex_28_invariants.py) distinguish 28 classes directly. The separate [upper-bound replay](../../validation/ring-chronology/check_six_vertex_28_forest.py) checks actual Cartesian motions joining the uniform drawings into 28 groups. The [subgraph criterion](six-vertex-subgraphs.md) extends the invariant comparison to every graph in the census.
