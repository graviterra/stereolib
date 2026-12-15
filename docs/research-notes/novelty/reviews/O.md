# O · When separate rings close but the whole structure cannot

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

O01–O06 concern [the overlap note, §§1–6](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/overlap-note.pdf). Its identically zero jumps are allowed. A solution assigns real heights and may put different vertices at the same height. A full chemical conformation with further constraints poses a different problem.

## O01

### A forced Z that every separate ring test misses

**Catalogue claim**

On three bridges, setting all eight sites to E forces absolute cap-depth differences of 0, 5.12 and 5.20 Å in the three pair tests. Each test passes by itself. The full projection allows 16 words and 1,440 anchored lifts. Every full word has Z at site eight. With flat bonds held flat the exact independent shoulder-error threshold for a new signing is 1/300 Å.

Evidence in snapshot · Written argument + Finite evidence

[overlap-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/overlap-note.pdf)

**Assessment** Candidate example with an exact tolerance. The mechanism of local consistency failing globally is established.

[Liberti, Iommazzo, Lavor and Maculan, Theorem 3 and §4.1](https://doi.org/10.5802/ojmo.18) formulate distance feasibility by cycle equations on a *common* system of edge differences. Separate existential tests can forget that common witness. In §1 the witnesses are cap separations. For all E the three sets of absolute values in units of 0.02 Å are {0,256}, {0,260}, {2,256,260,518}. Their pairwise intersections have one element each and the triple intersection is empty.

We independently enumerated the 65,536 shoulder signings, using two signs per site and jumps 128,128,130,130,129,129,129,131 times half the sum of the two signs. Equal bridge totals gave 1,440 anchored lifts over 16 words, each ending in Z. Enumerating the possible totals per word separately admitted 17 words, with only EEEEEEEE extra. For unequal signed bridge totals i,j,k the first possible common value under the shoulder errors occurs at max( |i−j|/8, |i−k|/12, |j−k|/12 )/50 Å by intersection of three closed intervals. The exact minimum over these triples is 1/300 Å. This changes an allowed signing under a specified independent error box with flat bonds fixed. It gives no threshold for unconstrained coordinate perturbation. Search interval distance geometry for explicit three-path obstructions with an optimal perturbation and compare the chemical realization separately.

**Next test**

Check interval distance geometry for matching three-path examples.

## O02

### A ring basis whose tables can be joined exactly

**Catalogue claim**

For any finite constraint graph use an undirected depth-first spanning forest. Its fundamental cycle vertex sets, bridge pairs and isolated vertices admit a running-intersection tree and contain every constraint scope. Two passes removing rows without support on the shared variables leave exactly the global projections.

Evidence in snapshot · Written argument

[overlap-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/overlap-note.pdf)

**Assessment** Established inference algorithm. The DFS construction is a short structural application.

[Beeri, Fagin, Maier and Yannakakis, Theorem 3.4, especially (7)–(9)](https://s3.us.cloud-object-storage.appdomain.cloud/res-files/500-jacm83a.pdf#page=10) give the equivalence between acyclicity, the local-to-global implication for arbitrary relations, existence of a full reducer and a join tree. [Brault-Baron, §2.2, Lemmas 7 and 9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol016-csl2012/LIPIcs.CSL.2012.137/LIPIcs.CSL.2012.137.pdf#page=5) records nested-incident-set elimination and the forbidden cycle test for β-acyclicity. The two passes through the join tree follow [Yannakakis's acyclic query algorithm](https://dblp.org/rec/conf/vldb/Yannakakis81.html).

The observation in Theorem 1 is that fundamental **vertex** scopes in undirected depth-first search are ancestral intervals. So are bridges and singletons. A deepest remaining variable ends all surviving intervals containing it, hence they are nested. A clique lies on a single ancestral path with adjacent extremes, so some interval covers it. That accounts for the constraint scopes as long as the graph encodes their full pairwise co-occurrence. For chemical rings the state must include all local predictions with a consistent frame and correspondence. Search the literature on directed path hypergraphs and cycle bases for an explicit DFS-to-join-tree statement before attributing originality to this choice of bags.

Additional reference · [Brault-Baron, Lemmas 7, 9](https://doi.org/10.4230/LIPIcs.CSL.2012.137)

**Next test**

Check directed tree-path hypergraphs and fundamental vertex bases.

## O03

### Exactly which spanning trees work for independent signed jumps?

**Catalogue claim**

Pairwise agreement on intersections of nonempty fundamental-cycle tables suffices universally exactly when their tree paths have no cyclic obstruction to β-acyclicity. The converse needs only magnitudes 0, 1 and 2. Bridge choices must also be nonempty.

Evidence in snapshot · Written argument

[overlap-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/overlap-note.pdf)

**Assessment** Candidate restricted converse. General acyclicity theory supplies sufficiency directly.

Here the variables are **edges** on fundamental tree paths. Chords belong to a single table each. The forbidden submatrix of Theorem 2 is the β-cycle of [Brault-Baron, Lemma 9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol016-csl2012/LIPIcs.CSL.2012.137/LIPIcs.CSL.2012.137.pdf#page=5). [Golumbic and Jamison, Theorem 2](https://www.cs.haifa.ac.il/~golumbic/papers/J16-The%20edge%20intersection-GJ1985-JCTB.pdf#page=4) give a related star representation for a *chordless cycle in the intersection graph of paths*. That hypothesis concerns the paths themselves. Two selected paths here can intersect at an unselected edge.

The contraction argument checks out. Contract all unselected tree edges. The consecutive selected edges are now incident, so the remaining line graph has a Hamiltonian cycle. A tree edge with nonleaf endpoints would be a cut vertex of that line graph. The contracted tree must be a star, hence any path sees at most two selected edges. In fact, in this setting α-acyclicity would also exclude the obstruction. The primal graph on selected variables contains a cycle. Chordality would force a triangle in that induced graph, while conformality would place three selected edges in one path, impossible.

A general theorem giving *some* bad relations still needs specialization. Put magnitude one on the selected spokes and zero on other tree edges. Chord magnitudes are zero for no spokes, one for one spoke, and zero for two spokes except for magnitude two on **every** chord using a chosen exceptional pair. Outward orientations then impose equality on each ordinary pair and opposition on that pair. Projections match on all intersections, including repeated pairs, but the selected loop of equations contradicts itself. Isolated bridge domains have to be nonempty. Search for a previous universality result restricted to these three signed magnitudes in graphic network matrices.

Additional reference · [Brault-Baron, Lemma 9](https://doi.org/10.4230/LIPIcs.CSL.2012.137)

**Next test**

Search graphic matrix obstructions with these restricted signs.

## O04

### Signed counts on cycles reconstruct actual edge signs

**Catalogue claim**

Heights with prescribed absolute edge differences exist exactly when additive signed counts by positive size can be assigned to the integer cycle lattice. Each simple cycle must have zero weighted sum, counts bounded by its multiplicities and the matching parities. Every such map comes from individual edge steps.

Evidence in snapshot · Written argument

[overlap-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/overlap-note.pdf)

**Assessment** Strong reduction to existing bounded tension and shortest-path theory. The application to coupled magnitudes is more specific.

For each size a orient the graph once, write rₑ for the indicator of size a and put xₑ=(sₑ+rₑ)/2 for a proposed signed step sₑ∈{−rₑ,rₑ}. Thus xₑ is integral with 0≤xₑ≤rₑ. On the integer cycle lattice prescribe Δ(C)=(Φₐ(C)+Σₑ Cₑrₑ)/2. The parity assumption gives integrality. This is exactly a bounded Δ-bond in [Felsner and Knauer, §3, Theorem 6](https://page.math.tu-berlin.de/~felsner/Paper/uld.pdf#page=8). Their lattice statement assumes feasibility. Likewise [Propp, Theorem 1, pp. 3–4](https://arxiv.org/pdf/math/0209005#page=3) starts with a nonempty set of orientations with prescribed circulation. Cut reversal connectivity for a fixed feasible circulation has a direct predecessor there.

The existence step for *every* prescribed map also has a short standard derivation. Extend Δ to an integral edge assignment w by making tree values zero and using the fundamental periods on chords. Solve for x=w+dt with dt the vertex potential difference. Each oriented edge gives two bounds on t, with costs rₑ−wₑ and wₑ. The cost on a directed simple cycle is (nₐ(C)−Φₐ(C))/2, nonnegative by assumption. An immediate backtrack costs rₑ. [The difference-constraints theorem, Theorem 3](https://www.isid.ac.in/~dmishra/doc/lec1416.pdf#page=8) gives integral shortest-distance potentials. The steps 2x−r realize exactly Φₐ. Repeat independently by size. The remaining weighted-zero constraint on Φ is precisely what lets the weighted steps integrate to scalar heights. Check earlier formulations for this coupled period criterion. The ordinary existence algorithm and the reversal principle have strong antecedents.

**Next test**

Check coupled period formulations for multiple magnitudes.

## O05

### Which graphs or measurement sets make independent cycle tests exact?

**Catalogue claim**

For finite simple graphs with labels from 0 through m, separate closure always suffices at m = 1, exactly on graphs without a K₄ minor at m = 2, and exactly on cyclically orientable graphs for m ≥ 3. With a fixed finite positive size set and zero allowed, universal sufficiency requires and is implied by rational independence. On graphs without a K₄ minor, each minimal dependence must have primitive coefficient length three, which also suffices.

Evidence in snapshot · Written argument

[overlap-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/overlap-note.pdf)

**Assessment** High-priority comparison candidate. The separate quantifiers and the dependence-length criterion are the parts to investigate first.

[Speyer, Theorem 1](https://arxiv.org/pdf/math/0511233#page=1) characterizes cyclically orientable graphs by blocks built by gluing cycles on edges. Speyer also [credits independent work by Gurvich](https://arxiv.org/pdf/math/0511233#page=2). See [Gurvich’s DIMACS report](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/2005/2005-08.html). The gluing argument explains sufficiency for arbitrary sizes. Translate a realization at a shared vertex, and reflect as needed along a shared edge. [The joint cycle formulation in distance geometry](https://doi.org/10.5802/ojmo.18) imposes the same signed differences on all occurrences of an edge. Here the hypothesis instead gives each simple cycle its own signs.

Theorem 4 classifies graphs where those quantifiers can be exchanged for *every* labelling in {0,…,m}. All graphs work for m=1 by parity. For m=2 precisely the K₄-minor-free graphs work. For m≥3 precisely the cyclically orientable graphs work. The three path pairs (1,1), (2,2), (1,3) permit respective pole separations {0,2}, {0,4}, {2,4}, exhibiting the extra obstruction at three positive sizes. Conversely a K₄ can fail using just 1,1,2 on its three opposite-edge pairs, although each separate cycle closes.

Theorem 5 fixes a finite set of allowed positive sizes, still permitting zero. All graphs work exactly for rationally independent sizes. Among K₄-minor-free graphs the criterion is that *every minimally dependent support* has a primitive integer dependency with sum of absolute coefficients three. This includes the ratio two. It is stronger than merely having a basis of such relations. Search especially one-dimensional signed distance completion and graph homomorphisms to distance graphs for the two-size and arbitrary-alphabet theorems. A theorem lowering the dimension of one globally Euclidean data set has different hypotheses.

**Next test**

Search signed line distances and graph homomorphism classifications.

## O06

### No fixed number of rings suffices to detect every forced letter

**Catalogue claim**

For any k a planar junction graph can force one Z even though changing it to E admits a simultaneous realization on every union of at most k simple cycles. Two positive jump magnitudes as close in ratio as desired suffice when path length can grow.

Evidence in snapshot · Written argument

[overlap-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/overlap-note.pdf)

**Assessment** Known graph substitution. Candidate quantitative restriction on local tests and jump alphabets.

Replacing an edge uv by ua,ub,ab,ac,bc,cv is exactly an Ore-composition with K₄, splitting its fourth vertex into parts of degrees two and one. See [Borodin et al., p. 3, definition of an Ore-composition](https://arxiv.org/pdf/1306.1477#page=3). The resulting inequality of endpoint colors and criticality under edge deletion are familiar. After t rounds 6·6ᵗ edges outgrow k times the circumference bound 4·4ᵗ. Theorem 6 exploits this to leave an omitted edge for every test while coding three colors by scalar heights. The shared witness can vary between tested unions.

The sharper candidate is Corollary 1. For H=3n, paths with n+1 jumps H and n jumps H+1 realize both ±2n and ±4n. Their all-E displacement modulo 6n belongs to [2n,4n], enforcing three colors. Zeroing one jump of the size appearing oddly allows that path to have displacement zero. The two positive sizes can approach ratio one. The lower bound 2n+1 is specific to a **uniform** subdivision with the designated edge on an old triangle. One of its two readings has an odd number 2r+1 of nonzero jumps, and (r+1)H≤r(H+1) forces r≥H. Search critical graphs with short circumference and local consistency for distance-constrained colorings. Passing partial witnesses through an unbounded chain of overlaps is outside this lower bound.

**Next test**

Check critical graph circumference and local distance coloring tests.

## O07

### An inward assignment needs a shared reference

**Catalogue claim**

A signed ratio using an arm triangle and opposing reference is affine invariant under the stated nondegeneracy assumptions. One phosphorus refinement has entries with opposite local volume signs and the same inward assignment relative to the basal ring. Four coordinate replays separate printed, calculated and crystal geometries.

Evidence in snapshot · Written argument + Finite evidence

[overlap-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/overlap-note.pdf) · [pascal-bridges.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/pascal-bridges.md)

**Assessment** Established affine geometry and published experimental assignments. The candidate contribution is a concrete diagnostic and robustness calculation on the coordinate records.

For a fixed triangle abc, divide the oriented volume against P by the oriented volume against reference G. This is the barycentric coordinate of P at vertex G in tetrahedron abcG. A common nonsingular affine transformation multiplies both determinants by the same factor. An arm permutation also cancels. The denominator must be nonzero, and the reference must have the intended physical meaning.

[Chen, Baldridge, Ho and Pascal, supporting information, Table 2, S9–S10](https://doi.org/10.1021/ja993503h.s001) and [the sulfide comparison, S41](https://doi.org/10.1021/ja993503h.s002) are the source structures. [The project transcription and controls](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/pascal-bridges.md) report opposite raw phosphorus signs within the inward assignment, stable relative signs and robustness to the chosen coordinate box. A split refinement provides alternative coordinates. It cannot establish an inversion event. The next independent test is the pair of [2018 phosphaphane structures](https://doi.org/10.1002/ejoc.201801106), preserving both alternatives of compound 2 and testing CCDC 1853272 and 1853273 separately.

**Next test**

Test CCDC 1853272 and 1853273 preserving both alternatives of compound 2.
