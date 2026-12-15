# T · Straight-edge motion and embedded graphs

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## T01

### Specify the allowed space before asking about completeness

**Catalogue claim**

Configurations are path components modulo one allowed relabeling. With effective semialgebraic data, one can ask whether an encoding merges or splits classes. Lean proves the reduction to connectivity and transport under stated assumptions.

Evidence in snapshot · Lean component + Written argument

[ConfigurationSpaceCells.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ConfigurationSpaceCells.lean) · [registration-and-ring-names.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/registration-and-ring-names.md) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#testing-an-encoding-against-allowed-motions)

**Assessment** Established decision machinery with a useful reduction for encoding audits.

[Basu, Pollack and Roy, Theorem 10.2, p. 24](https://arxiv.org/pdf/math/0603248#page=24) give quantifier-free descriptions of semialgebraically connected components. For a semialgebraic set over the reals these are its path components. In the [project formulation](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#testing-an-encoding-against-allowed-motions), take the finite union of products of a component with its image under each permitted relabelling. A merge or split is a point of one of the two set differences between that relation and equality of the encoding. Real quantifier elimination decides emptiness given effective data. The Lean contribution is the conditional reduction. For varying parameters check that component descriptions are obtained within each fibre. Moving between parameter values would change the problem.

**Next test**

Verify fibrewise treatment of varying parameters.

## T02

### All six-vertex simple graphs

**Catalogue claim**

Spatial-graph homology plus the ordered polygon type of every six-cycle suffices for labelled straight-edge motion. The replay covers 156 graph types × 3,120 order types. Classical invariants are inputs to this sufficiency statement.

Evidence in snapshot · Written argument + Finite evidence

[six-vertex-subgraphs.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-subgraphs.md) · [six-vertex-ring-motion.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-ring-motion.md) · [six-vertex-motion-census.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-motion-census.md)

**Assessment** Strong candidate for a sufficiency theorem combining earlier invariants.

[Shinjo and Taniyama, abstract](https://www.sciencedirect.com/science/article/pii/S0166864103001019) classify spatial-graph homology through constituent links and Simon invariants on subdivisions of K₅ and K₃,₃. [Calvo, pp. 11–12](https://arxiv.org/pdf/math/9904037#page=11) classifies ordered hexagons. [Glushak, p. 779](https://www.mathnet.ru/eng/rm9227) already combines K₅, triangle linking and hexagon tests for lower bounds. The [project theorem](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-subgraphs.md) asserts sufficiency of the fuller set for every simple six-vertex graph with labels fixed, variable edge lengths and angles, and no local hand constraints. Ambient isotopy alone does not impose straight edges.

We reran the 156 graph types against 3,120 order types. The sum over graphs was 1,506 labelled components and 399 after automorphisms. Retaining the unsubdivided K₅ readings while dropping the additional Simon tests merged cases for eight graph types. The next audit should independently certify connectedness of each uniform cell and realizability of the 9,000 walls. The Shinjo–Taniyama comparison used the published abstract.

**Next test**

Independently certify uniform cell connectedness and 9,000 walls.

## T03

### The disputed count of 28

**Attribution unresolved.** Check the dissertation indexing before claiming a first correction.

**Catalogue claim**

K₅ with one vertex added adjacent to two clique vertices has 28 labelled motion components by the proposed certificate with 3,092 motions. An earlier paper reports a lower bound of 30. This is a reconciliation target.

Evidence in snapshot · Written argument + Finite evidence

[six-vertex-28-certificate.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-28-certificate.md)

**Assessment** Genuine conflict with the printed bound on the identified graph. A priority and erratum check remains open.

[Glushak, English p. 778, item (m)](https://www.mathnet.ru/eng/rm9227) and [Russian p. 178, item (н)](https://www.mathnet.ru/rus/rm9227) both print 30 for G₃(12). It is on the **first** article page. Both texts were accessible. The short proof sketch does not enumerate the 30 cases. Harary’s *Graph Theory*, Appendix 1, printed p. 224, shows the third 12-edge graph as K₅ plus a sixth vertex joined to two clique vertices with their original edge retained. We checked that scan and the corresponding drawing in [Clancy, Haythorpe and Newcombe, Fig. 29](https://ajc.maths.uq.edu.au/pdf/78/ajc_v78_p209.pdf#page=61). Both sides of the comparison use paths of linear embeddings of a fixed graph. Relabelling or forbidding all intermediate coplanarities would change the comparison.

We replayed both parts of the [28 certificate](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-28-certificate.md). The three seeds give four signatures with no trefoil and 24 with one. Suppressing curl gives only 16 signatures. The upper certificate connects 3,120 positions by 3,092 paths in 28 trees, with 204,072 disjoint edge-pair checks. An important lead is the [Russian dissertation abstract transcription, table before Theorem A.3](https://fizmathim.com/lineynye-vlozheniya-grafov-v-trehmernoe-evklidovo-prostranstvo). It displays 28 as a lower bound beside (12,3). The transcription lacks the figure needed to confirm the numbering. Check Figure 4, §4.1 and the appendix drawings on pp. 118–128 of the original dissertation. Obtain the original thesis figures and computations before attributing a correction or diagnosing the discrepancy.

**Next test**

Obtain original dissertation figures and case tables before attributing an erratum.

## T04

### Hand without knots or disjoint rings

**Catalogue claim**

In a subdivided edge of K₅ the specified mirror pair has unknotted cycles and no disjoint cycles. Two colours never distinguish it among 24 patterns, while three work for 9 of 180. The criterion specifies which sites differ.

Evidence in snapshot · Written argument + Finite evidence

[six-vertex-cage-colours.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-cage-colours.md)

**Assessment** Specific geometric example plus an elementary stabilizer count.

On the [project’s subdivided K₅ pair](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/six-vertex-cage-colours.md), the [Simon invariant in graph homology](https://www.sciencedirect.com/science/article/pii/S0166864103001019) changes sign under an odd permutation of the original five vertices. The two ends of the subdivided edge form one block, the other three vertices a second. A repeated colour within either permits an odd exchange. If both blocks have distinct colours internally, none survives. Thus q colours yield q times the product of the counts of two- and three-element colour subsets, among q times the corresponding multiset counts. This gives 0 of 24 and 9 of 180. Sufficiency of an odd exchange for this particular pair uses T02 and the absence of any knotted cycle. Check earlier coloured spatial K₅ examples before claiming an independent graph theorem.

**Next test**

Check earlier coloured K₅ examples for this pair.

## T05

### Removing side trees from a motion test

**Catalogue claim**

Retain the full allowable atom correspondences. At four retained bonds keep the full tetrahedral constraint, at three keep one signed volume, and at two the hand can be restored along a suitable core path. Adjacent centres and branched trees are included.

Evidence in snapshot · Lean component + Written argument

[tetrahedral-ring-core.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/tetrahedral-ring-core.md) · [straight-bond-ring-configurations.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/straight-bond-ring-configurations.md)

**Assessment** Candidate extension under additional geometric constraints.

[Glushak, Theorem 1, p. 28](https://www.mathnet.ru/rus/znsl1628) already treats unconstrained reductions to small cores and short cycles. The Russian text is accessible, though some extracted symbols are corrupted. The [project reduction](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/tetrahedral-ring-core.md) requires strict interiority and retained hand at designated four-coordinate atoms. Keep four retained rays with the full constraint, three with an oriented volume condition, and two with freedom to restore the hand along a suitable core path. The original decorated graph still determines admissible correspondences. The central claim to check is the simultaneous extension across adjacent marked centres and branched trees, including endpoint matching. The local Lean calculations leave this global path argument in prose.

**Next test**

Audit simultaneous path lifting and matching prescribed endpoint hands.

## T06

### What a short unicyclic name must retain

**Catalogue claim**

With the side-tree reduction one polygon decides the motion. The 3–7 edge classifier transports ordered knot, curl and traversal data under the permitted correspondence. A reversed heptagon and its mirror illustrate why the action matters.

Evidence in snapshot · Written argument + Finite evidence

[short-ring-motion-names.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/short-ring-motion-names.md) · [heptagon-motion.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/heptagon-motion.md)

**Assessment** Prior polygon classification, with a candidate extension to decorated correspondences via T05.

[Calvo, pp. 11–16, especially Theorem 3](https://arxiv.org/pdf/math/9904037#page=11) gives the five ordered hexagon types and the heptagon distinction. On figure-eight heptagons reflection and cyclic change preserve the geometric component index, while traversal reversal exchanges it. [Glushak, Theorem 1(3)](https://www.mathnet.ru/rus/znsl1628) treats unconstrained graphs reducing to short cycles. The [reader](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/short-ring-motion-names.md) combines these results with decorated graph matching and strict centres. Audit cyclic starts, reversal and hand transport under the same correspondence. Menthol is a validation case.

**Next test**

Check reversal, cyclic action and hand transport.

## T07

### A diether with 36 classes, 46 including mirrors

**Catalogue claim**

For the 48 deposited structures, 30 certified motions with all 210 bonds straight close the gap between separation bounds and equivalences. Reflections give six self-mirror classes and twenty pairs. A 20-element group detects end exchange.

Evidence in snapshot · Written argument + Finite evidence

[straight-bond-ring-configurations.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/straight-bond-ring-configurations.md) · [diether-affine-meridians.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/diether-affine-meridians.md) · [saturated-diether-end-exchange.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/saturated-diether-end-exchange.md) · [saturated-diether-topology.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/saturated-diether-topology.md) · [ring-motion-replays.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/ring-motion-replays.md)

**Assessment** Direct prior method. The specific finite quotient and exact structure census warrant separate credit.

[Brejevs and collaborators, Oberwolfach Report 43/2024, p. 2518](https://ems.press/content/serial-article-files/50050#page=8) explicitly propose counting epimorphisms to finite groups with prescribed conjugacy classes for each edge meridian. The [project’s maps to AGL(1,5)](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/diether-affine-meridians.md) are automatically onto. A nonidentity translation generates the translation subgroup and a multiplier 2 or 3 generates its quotient of order four. The method therefore overlaps even at the level of surjectivity. The [specific classification](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/straight-bond-ring-configurations.md) uses 30 full paths on 208 atoms and 210 straight bonds to obtain 36 classes on 48 deposited structures and 46 including mirrors, six achiral and twenty pairs. Compare earlier applications of this group and independently replay interval coverage at path joins.

**Next test**

Search for that group on diethers and verify interval certificates at joins.

## T08

### Two poles and an extra invariant

**Catalogue claim**

Parallel two-bond paths between two unconstrained poles have connected labelled motion space, with or without the direct edge. Two strict bridgeheads can introduce a third invariant already on bicyclo[1.1.1]pentane.

Evidence in snapshot · Written argument + Finite evidence

[two-pole-ring-motion.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/two-pole-ring-motion.md) · [marked-bicyclopentane.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/marked-bicyclopentane.md)

**Assessment** Small unconstrained cases known. The arbitrary spatial construction and strict variants are candidates.

[Glushak, Theorem 1(2)](https://www.mathnet.ru/rus/znsl1628) covers unmarked K₂,₃. [Morphing Planar Graph Drawings Through 3D](https://arxiv.org/abs/2210.05384) treats planar endpoints. The [project construction](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/two-pole-ring-motion.md) starts from arbitrary embedded K₂,ₙ, optionally with the pole edge. Distinct radial half-planes followed by distinct radii let the bridges pass to a standard drawing. When both poles are strict on [three bridges](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/marked-bicyclopentane.md), the median sign on same-side cases gives six labelled components in total. Four shared ligands lead to twelve by T10. Check earlier spatial morphing results allowing nonplanar initial drawings and the separate marked hypotheses.

**Next test**

Check earlier arbitrary spatial endpoint and marked results.

## T09

### Motion of K₃,ₙ from pairs and triples

**Catalogue claim**

With apices off the base plane, record sides, majority comparisons and the dissenting coordinate on each edge of directed triangles. These decide the component. Permitting plane crossings leads to an oriented circular sequence of components with crossing restrictions.

Evidence in snapshot · Written argument

[three-pole-majority-theory.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/three-pole-majority-theory.md) · [three-pole-base-crossings.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/three-pole-base-crossings.md) · [three-pole-molecular-examples.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/three-pole-molecular-examples.md)

**Assessment** A known triangle restriction enters a stronger candidate connectivity criterion.

[Chindelevitch and Harutyunyan, preprint, P4a–b, p. 5](https://arxiv.org/pdf/2607.26690#page=5) describe the distinct dissenting voters on a directed triangle for three orders. That restriction also follows by counting six required strict supports. The [project’s fixed-side claim](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/three-pole-majority-theory.md) recovers components from side, majority comparisons and dissenters on cyclic edges. The substantive steps are uniqueness of a terminal triple from those data and star-shapedness in the chosen chart. [Allowing plane crossings](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/three-pole-base-crossings.md) adds an oriented circular order of strongly connected blocks and restrictions on cuts. Check work on connectedness of profiles with fixed majority under adjacent swaps, including ties and free singleton crossings.

**Next test**

Compare connectedness of profiles under legal adjacent swaps and free singleton motion.

## T10

### A shared tetrahedron yields linear inequalities

**Catalogue claim**

For K₄,ₙ with all apices strictly inside one common tetrahedron, a gap among barycentric ratios classifies pair contacts. Log coordinates turn the component test into strict linear inequalities. Three apices give 276 labelled components and five classes after exchanges.

Evidence in snapshot · Written argument + Finite evidence

[common-tetrahedron-ring-motion.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/common-tetrahedron-ring-motion.md)

**Assessment** Candidate exact contact criterion and census. The convexity step is standard.

[Ardila and Ceballos](https://arxiv.org/abs/1111.2966) study systems of permutations in mixed subdivisions. This is an adjacent setting with full orders. For [strictly interior apices of K₄,ₙ](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/common-tetrahedron-ring-motion.md), only the middle gap in four barycentric ratios must stay open. The lower pair uniquely minimizes a two-coordinate sum after taking logs. Equivalently these inequalities select a vertex of the hypersimplex Δ(2,4). Intersection of the resulting open linear regions proves connectivity. The three-apex tally is 2 × (6 + 36 + 96), or 276 labelled components, giving five classes after exchanges. Check prior middle-level order arrangements, and verify the tally independently via feasibility of the strict inequalities.

**Next test**

Check middle-level arrangements and independently enumerate strict feasibility.

## T11

### Strict interiors at all seven sites

**Catalogue claim**

The strict K₄,₃ carbon model with four pendant hydrogens has 1,248 labelled components, reducing to twelve classes in six mirror pairs. Every class is chiral under those rules.

Evidence in snapshot · Written argument + Finite evidence

[strict-seven-site-cage.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/strict-seven-site-cage.md)

**Assessment** Specific constrained count worth a second independent derivation.

[Linial, Lovász and Wigderson](https://doi.org/10.1007/BF02122557) address feasibility. The [seven-site graph](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/strict-seven-site-cage.md) combines strictness on the three common interior apices with strictness at four sites each bearing a pendant hydrogen. This changes the component problem from T10. The proposed counts are 1,248 labelled components and twelve classes in six mirror pairs. Recompute the action of every constitution-preserving permutation on the combined constraints, including mirror fixed points. This tests geometric chirality under the model without predicting physical stability.

**Next test**

Recompute permutation action and mirror fixed points.

## T12

### Testing straight chords along conformal motion

**Catalogue claim**

For the specified conformal family a quadratic equation locates candidate crossings of initially noncoplanar quadruples. A second test filters actual segment contacts. Related determinants detect changes of local hand.

Evidence in snapshot · Written argument

[conformal-straight-bond-motion.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/conformal-straight-bond-motion.md)

**Assessment** Direct consequence of classical inversion geometry with a useful computational specialization.

The [derivation in equation (15)](https://arxiv.org/pdf/0903.0522#page=11) gives the special conformal transformation. A sphere becomes a plane when it contains the moving pole. For a pole on the specified inverse-linear ray, the sphere equation becomes quadratic. The [project’s rank-one determinant formula](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/conformal-straight-bond-motion.md) also covers initially coplanar rows algebraically. [Brochu et al., p. 2](https://www.cs.ubc.ca/~rbridson/docs/brochu-siggraph2012-ccd.pdf#page=2) treat collision predicates for linear trajectories. Test poles, double roots, identically coplanar cases and segment containment before using the quadratic as a collision certificate. Bonds are redrawn as straight chords at each instant.

**Next test**

Test poles, identically zero polynomials, double roots and chord overlap.

## T13

### Boundary routing and simultaneous graphs

**Catalogue claim**

Disjoint boundary paths give the strict tetrahedral feasibility test. For piecewise-linear embeddings the local and spatial comparisons must use the same graph map.

Evidence in snapshot · Written argument

[tetrahedral-boundary-routing.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/tetrahedral-boundary-routing.md) · [spatial-graph-recognition.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/spatial-graph-recognition.md)

**Assessment** Direct application of two existing graph theorems.

[Lovász, Corollary 1.3.3 and Theorem 1.3.5](https://www2.math.ethz.ch/t3/fileadmin/math/ndb/00238/07403/Lovasz_eth_rubcon.pdf#page=2) explains the Linial–Lovász–Wigderson rooted condition. In three dimensions four disjoint routes from each designated vertex to distinct free boundary sites enable a general-position rubber-band realization. The [chemical interpretation](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/tetrahedral-boundary-routing.md) concerns simultaneous strict interiors without prescribing every hand separately. [Friedl, Munser, Quintanilha and Santos Rego, Theorem 7.13](https://doi.org/10.1017/S0013091524000087) address decorated spatial-graph recognition. To enforce one map for [local and spatial matching](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/spatial-graph-recognition.md), enumerate allowed maps and enforce each by colours. Check the precise equivalence relation in applications. A piecewise-linear ambient isotopy may bend edges.

**Next test**

Keep arbitrary prescribed hands and straight-edge paths distinct from those prior conclusions.
