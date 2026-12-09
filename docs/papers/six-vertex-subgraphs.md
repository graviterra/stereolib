# Graph homology and the shapes of hexagons determine straight-edge motion at six vertices

**Theorem.** Fix a simple graph on six labelled vertices and two embeddings in three-dimensional space with one straight segment per edge. They are joined by a continuous motion through such embeddings exactly when

1. the two embeddings are spatial-graph-homologous, and
2. every corresponding six-cycle has the same labelled geometric hexagon type.

Vertex identities and ambient orientation stay fixed. Each six-cycle must use the same first vertex and traversal when compared at the two endpoints. Bond lengths and angles may vary. This theorem does not impose continuous constraints on tetrahedra, double bonds or coordination frames.

Spatial graph homology is an established equivalence. [Reiko Shinjo and Kouki Taniyama, *Topology and its Applications* 134 (2003), 53–67](https://doi.org/10.1016/S0166-8641(03)00101-9) characterize it by the signed linking number on each pair of disjoint cycles and the signed Simon invariant on every subgraph homeomorphic to K₅ or K₃,₃. [Jorge Alberto Calvo](https://arxiv.org/pdf/math/9904037) classifies labelled hexagons. An unknot has one type. Each trefoil hand has two geometric types distinguished by curl. Our finite calculation proves the sufficiency of these two existing classifications together at six vertices.

The numerical assertion includes all 44 disconnected graph types. Here the interpretation can also be checked without extending any connected-graph convention. Each nontrivial component has at most five vertices. A pair of cycles in different components can only be a pair of triangles. Among the disconnected graphs, the only readings that distinguish motions are the K₅ reading in K₅ plus an isolated point and the linking number of the two triangles. Each is preserved under spatial graph homology. Conversely every straight-edge motion gives an ambient isotopy, hence a spatial graph homology. Isolated points create no additional component.

**Consequences.** In a graph without a six-cycle, spatial graph homology alone suffices. For any six-vertex graph, ambient piecewise-linear isotopy with vertex correspondences fixed, together with agreement of curl on every trefoil hexagon, is equivalent to straight-edge motion. Indeed ambient isotopy preserves graph homology and the ordinary knot type of every cycle. In particular, two ambient-isotopic drawings without trefoil hexagons allow a straight-edge motion. No conclusion for seven vertices follows from the finite computation.

## Reproduce the classification

[Download the six-vertex reproduction package](data/reproduction/six-vertex-ring-motion.zip). Extract it into an empty directory and follow `START-HERE.md` to run the 13 focused Python replays with assertions enabled. The unmarked six-vertex classification uses a mathematical argument and exact finite computation. The package’s Lean file concerns the related marked bicyclopentane construction. The [earlier ring-motion packages](ring-motion-replays.md) supply background replays referenced in accompanying reports.

## Two small witnesses for the missing information

Use six integer points $p_i=(i,i^2,i^3)$ for $i=0,\ldots,5$, and compare them to their reflections $(-i,i^2,i^3)$. On these same coordinates consider two different bond sets.

| Graph | What the cycle and triangle tests find | What separates the two labelled drawings |
|---|---|---|
| K₃,₃ with ordered parts 0,1,2 and 3,4,5 | All six Hamilton cycles are unknots. There are no triangles. | Its Simon invariant changes from −1 to +1. |
| K₅ on 1,…,5 with edge 1–2 replaced by 1–0–2 | All six Hamilton cycles are unknots. There is no direct K₅, no K₃,₃ and no disjoint triangle pair. | The Simon invariant of the subdivided K₅ changes from +1 to −1. |

The four small JSON inputs are the [bipartite graph](data/six-vertex-motion/k33-moment.json), [its mirror](data/six-vertex-motion/k33-moment-mirror.json), [the subdivided clique](data/six-vertex-motion/subdivided-k5-moment.json) and [its mirror](data/six-vertex-motion/subdivided-k5-moment-mirror.json). These are labelled results. Permitting automorphisms can identify mirror drawings. For the subdivided clique, [this mirror pair requires at least three types of site label to remain distinguishable](six-vertex-cage-colours.md). A replay that looks only for induced or unsubdivided complete graphs misses the second witness.

## Computing the readings

The [endpoint reader](../../tools/six_vertex_subgraph_profile.py) accepts six exact coordinate triples and a list of edges. It tries every possible occurrence, including occurrences with extra edges between their vertices. At six vertices the full inventory on K₆ is short.

| Subgraph accessed by its vertex labels | Possible occurrences in K₆ |
|---|---:|
| Two disjoint triangles | 10 |
| K₅ | 6 |
| K₃,₃ | 10 |
| K₅ with one subdivided edge | 60 |
| A based and directed representative of each unoriented six-cycle | 60 |

There can be no longer subdivision of either Kuratowski graph at this size. Each reading remains indexed by the actual vertex labels. Sorting readings while discarding those labels could identify unrelated atom correspondences.

For the Simon invariant the reader uses the signed crossing formula of [Nikkuni and Taniyama, Section 2](https://arxiv.org/pdf/0708.0066#page=6), with the following orientation convention. Direct K₃,₃ edges from the first ordered part to the second. For disjoint edges $i j$ and $k l$, the weight is the product of the cyclic signs of $i,k$ in their part and $j,l$ in theirs. For K₅, orient each edge from smaller to larger within its ordered five branch vertices. An edge pair $ab,cd$ has weight equal to the permutation sign of $a,b,c,d,e$, with $e$ the remaining branch vertex. Signs reverse when either edge orientation reverses, and exchanging the two complete edges leaves the weight unchanged. At a vertex the coefficients of the remaining eligible incident edges cancel. These primitive coefficients give the usual signed Simon sum, up to the global sign chosen for each labelling. For a subdivided edge, sum the directed crossings along its two segments and test disjointness on the original K₅ edges.

The code uses an exact projection. For a degenerate input drawing it first moves to general position by a sufficiently small rational perturbation. Each four-point volume along the perturbation is a cubic with a nonzero Vandermonde leading coefficient. A simultaneous bound keeps its lowest nonzero term dominant for all positive times along the path. Input embeddedness covers time zero. This preserves every component and also works for planar drawings.

## Why matching readings is sufficient

The [exhaustive replay](../../validation/ring-chronology/check_six_vertex_subgraph_invariants.py) compares these readings with the [six-point component computation](six-vertex-ring-motion.md). For each of the 156 graph types it examines all 3,120 general-position order types. Each component yields just one reading vector, and no two components of the same labelled graph have the same vector. This comparison uses 486,720 graph and order-type pairs. General-position representatives suffice by the perturbation argument. The replay calculates ordinary K₅'s Simon invariant both by signed crossings and by the majority sign of its five affine dependence coefficients. They agree on every order type.

Taking only the five-clique sign, triangle linking numbers and labelled hexagon types already succeeds on 148 graph types. Each of the remaining eight graphs has precisely one pair of components with equal readings. The smallest is K₃,₃, with 26 components and 25 distinct readings before adding its Simon invariant. Including the two additional kinds of Simon readings separates every pair. The [census](six-vertex-motion-census.md) lists the total and mirror counts. For chemical comparison with interchangeable atoms, one must still transport the entire indexed set by the same graph isomorphism and retain every other chemical endpoint constraint.

Run the following check with the dependencies of the six-vertex reader.

```sh
python3 tools/six_vertex_subgraph_profile.py docs/papers/data/six-vertex-motion/subdivided-k5-moment.json
python3 validation/ring-chronology/check_six_vertex_subgraph_invariants.py
```

## An independent check of the six-point signs

[Finschi’s rank-four catalogue on six points](https://finschi.com/math/om/?p=catpc&card=6&rank=4) records the orientation signs of ordered tetrahedra. We expanded the catalogue entries under relabelling and orientation reversal, using the column order printed in the catalogue. The resulting sign patterns agree entry for entry with all **3,120 general-position cases** and all **9,000 walls** where exactly one tetrahedron is flat. This checks the input to the component calculation. The motion criterion also uses the proof that identifies which walls a given graph can cross.

For the complete graph K₆, the [same replay](../../validation/ring-chronology/check_six_vertex_published_controls.py) finds one linked pair of triangles and no trefoil in 20 labelled components. Each of the other 240 has three linked pairs and one trefoil.

```sh
curl -fL 'https://finschi.com/math/om/?p=catpc&card=6&rank=4' -o OT-6-4.html
python3 validation/ring-chronology/check_six_vertex_published_controls.py OT-6-4.html
```

## What individual ring shapes miss on a larger graph

Take two 32-carbon rings joined by one bridge. In the [deposited coordinates](data/alkene-link-types/whitehead-min-32.sdf) they form a Whitehead link. Translate just the second ring by 100 Å along the x-axis. Both endpoint graphs are embedded. Every vector between two vertices of the same ring is unchanged, so each individual ring keeps its exact shape. At the second endpoint a plane separates the rings. Their Conway polynomial changes from −z³ to zero, although their linking number is zero at both endpoints. A crossing-free motion of the connected graph between these endpoints would give a crossing-free motion of the ring pair, which that polynomial rules out. The translation constructs the second endpoint and makes no claim to be an allowed motion between them.

The [exact-coordinate replay](../../validation/ring-chronology/check_whitehead_translated_cage.py) checks all 2,080 heavy-bond pairs at each endpoint. The comparison concerns the 64-site straight-edge graph with variable bond lengths. The stretched bridge has no proposed molecular energy or lifetime.

```sh
python3 validation/ring-chronology/check_whitehead_translated_cage.py
```
