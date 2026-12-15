# W · Ideal six-rings and the limits of local orientation tests

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

The nine records refer to [When every small set of ring orientations fits](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf). This review compares the stated model with primary papers on linkages, constraint networks, self-avoiding walks, molecular distance geometry, tensegrity and molecular chirality. A candidate merits a closer priority search. The papers checked here cannot establish historical priority.

## W01

### Two shared bonds make the local geometry discrete

**Catalogue claim**

Two six-rings sharing a two-bond path obey a sum-of-squares identity that forces parallel translated spans. In three dimensions the far sites have only the chair or specified boat choices. For open strips this gives a planar walk with turn cosine 1/3 and an explicit reconstruction. The alignment bound has formal support.

Evidence in snapshot · Lean component + Written argument

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf) · [HexagonResults.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonResults.lean)

**Assessment** Known conformer types, with a possible geometric contribution in the exact alignment and discrete reduction.

[O’Hara, Theorem 3.1 and Corollary 3.2, pp. 7–8](https://arxiv.org/pdf/1105.5046#page=7) treats a single unit hexagon. At the tetrahedral angle its configuration space modulo proper rigid motions has two isolated chair points and a circle containing the boats. [Natarajan et al., supporting information, §S1](https://journals.iucr.org/e/issues/2008/12/00/ci2727/) already describe the chair–chair, chair–boat and boat–boat possibilities in bicyclo[3.3.1]nonane systems and report a substituted example. The familiar list has clear precedence.

The exact claim in §§2–3 concerns two cycles whose **maximal shared path has length two**. Their other routes have distinct first and last rays. The sum of squares forces two translated spans and suppresses the single-ring continuum even though the torsions are free. Its alignment identity holds in arbitrary inner-product dimension. The two distal choices and the planar strip representation use three dimensions. For a maximal overlap of length three use the separate argument in §10. The catalogue should make that distinction explicit. Next compare classical conformational calculations for ideal bicyclo[3.3.1]nonane with the equalities themselves, including any assumptions of symmetry or preselected torsion.

**Next test**

Check ideal bicyclo[3.3.1]nonane equations without torsion assumptions. Specify maximal shared path length.

## W02

### Five hands are impossible together and any four can fit

**Catalogue claim**

On the seven-rung, 21-carbon strip, the interior word −+++− in the note’s order forces two sites to coincide. Dropping one sign gives 2, 4, 4, 4 or 2 labelled placements up to proper rigid motion. The best minimum over all distinct sites is 1/9 for either outer release and 1 for the others. Lean checks the obstruction, releases, thresholds and planar counts. The spatial orbit interpretation is written.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf) · [HexagonStripThreshold.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonStripThreshold.lean) · [HexagonEnumeration.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonEnumeration.lean)

**Assessment** Specific geometric example with independently reproduced counts.

[Gottlob, §4.2, Proposition 4.2, pp. 14–15](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf#page=14) gives the general equivalence between representation by bounded arity constraints and equality with the join of all projections. An abstract Boolean relation can easily fail this test. For example, removing a single word from a binary cube leaves every proper projection full. The interest here lies in a small geometric realization.

In §§1, 3 and 7 the sign order at A is previous rail atom, next rail atom, rung centre. The five signs −+++− force X₁ = X₅. We independently enumerated 128 turn choices including terminal choices using scaled integer coordinates in the basis (1, i√8). For crossings we tested the planar rail segments and intersections at a common height of the half-rungs. There were 88 embedded placements up to proper rigid motion. The five single omissions gave 2, 4, 4, 4, 2, with optimal **squared** minimum separations 1/81, 1, 1, 1, 1/81 across all distinct sites. Thus the outer omissions require a clearance below one. The result concerns indexed signs on this graph. No inference of smallest possible molecule follows. Next search caged-alkane embedding catalogues for this seven-rung graph, including reflected order conventions.

**Next test**

Check seven-rung cage catalogues with both determinant conventions. No minimum-size claim.

## W03

### No fixed bound on signs per test

**Catalogue claim**

For every k a strip with L = 132(k + 2) steps per rail has an impossible assignment whose every restriction to at most k recorded signs extends on that same graph. Thus no conjunction of bounded-size tests on those signs can decide feasibility at all lengths. Auxiliary state can still help.

Evidence in snapshot · Lean component + Written argument

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf) · [HexagonEmbedded.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonEmbedded.lean) · [HexagonResults.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonResults.lean)

**Assessment** Strong candidate for a geometric realization theorem. The logical implication is established.

[Gottlob, §4.2, Proposition 4.2 and Theorem 4.3](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf#page=14) treats joins of projections and the recognition problem for arbitrary binary tables. [Lindorfer and Woess, Theorem 1.1, p. 2](https://arxiv.org/pdf/1903.02368#page=2) classify regularity and context-freeness of walks in deterministically labelled quasi-transitive graphs. Neither theorem entails this geometric obstruction. In particular, regularity and bounded arity are different. The regular language of even-weight words fails every fixed arity bound as length grows, since any proper subset of the bits can be completed with the desired parity.

The key feature of Theorem 1 in §§4–5 is one impossible assignment per k on a fixed strip for that k, whose restriction to **any k positions**, however far apart, extends on that same strip. The k+1 repairs have disjoint sets of changes and retain separation at least one. This argument says nothing about the computational complexity of carrying auxiliary geometric information. Next compare against lower bounds on certificate complexity for geometrically encoded self-avoidance. In that terminology the missing word has no certificate of nonmembership of size k.

**Next test**

Search certificate complexity lower bounds for geometric self-avoidance.

[Shorter geometric construction](../working-notes/geometry.md)

## W04

### A positive tolerance for every strip size

**Catalogue claim**

For the unbounded family, errors up to (12L²)⁻² in each squared bond length and each local bond dot product preserve the obstruction at minimum nonbonded distance 4/5. The permitted error shrinks with the length. Exact repairs remain feasible.

Evidence in snapshot · Lean component + Written argument

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf) · [HexagonStability.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonStability.lean)

**Assessment** Quantitative refinement with a length-dependent constant.

[Holmes-Cerfon, Theran and Gortler, Theorem III and Corollary 3.3, pp. 14–15](https://arxiv.org/pdf/1908.03802#page=14) bound deviations in a neighbourhood or along a deformation under explicit stress and spectral assumptions. Their estimates already exhibit square-root dependence in prestress-stable cases. Even compactness alone gives some positive tolerance for each fixed graph here. Place one vertex at the origin, extract a convergent subsequence of increasingly exact placements and use the nonzero limiting local determinants to retain the signs. The forced collision violates the positive clearance.

Section 6 supplies a specific global estimate for this family without needing a continuous deformation from the exact collision. Squared bond lengths and outgoing dot products each have tolerance 1/(144L⁴). The resulting displacement bound 9L²√ε equals 3/4, below the imposed 4/5. The proof's value is the uniform formula as a function of length. No optimal exponent, length-independent laboratory tolerance or measured uncertainty is established. Next check if the same exponent follows directly from a uniform bound on a rigidity matrix restricted to the chosen sign branch.

**Next test**

Compare against singular-value bounds on the prescribed branch. No optimal exponent claimed.

## W05

### A sharp change from arbitrarily large tests to pairs

**Catalogue claim**

On strips with L ≥ 5, include all nonbonded carbon pairs, even at graph distance two. For inclusive minimum distance r ≤ 1, test size is unbounded over lengths. For 1 < r ≤ √(8/3), exactly eight words remain, with alternating interior and free ends. Pair tests suffice. Above √(8/3) no placement exists. A strict inequality moves each boundary to the next case.

Evidence in snapshot · Lean component + Written argument

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf) · [HexagonClearance.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonClearance.lean) · [HexagonResults.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonResults.lean)

**Assessment** Strong candidate for a precise combined classification.

The idea of excluding nearest-neighbour contacts is classical. [Guttmann, Parviainen and Rechnitzer, §3 and Theorem 5, p. 8](https://personal.math.ubc.ca/~andrewr/pubs/saw312_sub.pdf#page=8) recall Watson’s bijection between self-avoiding walks and neighbour-avoiding walks on a covering lattice. This changes the underlying graph and counts walks. Here the graph stays fixed, all nonbonded carbon pairs count, and the observable is the projected hand word. [Gottlob, §4.2](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf#page=14) supplies the interpretation of a pair test.

The substantive conjunction in §§7–9 is the unbounded obstruction at inclusive r = 1, the four-sign window forcing a two-sign incompatibility for r > 1, and simultaneous attainment of √(8/3) for every surviving word. For L ≥ 5 the two end signs and the first interior sign are free. This gives eight words, with one-site checks insufficient. The upper ceiling itself follows immediately from a two-bond span. It depends on counting graph-distance-two pairs. Under a strict cutoff both endpoints shift regimes. The conclusion concerns existence of placements, with no motion or energy claim. Next compare induced-walk classifications on fixed-angle chains with attached sites, especially those imposing a strict exclusion on every nonconsecutive pair.

**Next test**

Search induced-walk classifications with fixed angles and side sites. Keep two-step pairs in the cutoff.

## W06

### A finite reconstruction test for a covering family of six-rings

**Catalogue claim**

Join six-cycles sharing at least two consecutive bonds. If a component of two or more cycles covers every carbon site, there is a search using one binary choice per undecided ring and exact rational operations. With f undecided rings the cost is 2^f times a polynomial in graph size. Every bond need not be covered.

Evidence in snapshot · Written argument

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf)

**Assessment** Distinct sufficient condition for discretization. Binary branching and sphere intersection are established methods.

[Mucherino, Lavor and Liberti, Definition 3, conditions B1–B2 and §4](https://www.lix.polytechnique.fr/~liberti/ddgp.pdf#page=5) start from four mutually measured atoms, then require three earlier measured neighbours at each placement. The graph of given distances for an ideal carbon graph G is G², since squared two-step spans are fixed. Theorem 3 in §10 can start even where that ordering fails.

Here is a direct separation. In the nine-site graph with paths AXB, AUCVB and AWDYB, the only four-cliques of G² are {A,U,W,X} and {B,V,X,Y}. We checked all 126 four-subsets. Starting with either clique, each remaining vertex has exactly two known distances to the clique. Thus B2 fails immediately. Both hexagons form a valid covering component. Their joint metric identity fixes the missing directions, allowing at most one binary choice per undecided ring. Propagation with exact rational operations after scaling and a final check of unused bonds then give the claimed 2ᶠ times polynomial bound. This separates the condition from the cited ordering, while leaving overlap with methods that place several atoms at once open. Search those methods and algebraic completion of nongeneric distance data next.

**Next test**

Check methods placing clusters of atoms at once and algebraic completion of nongeneric data.

## W07

### When contacts force a boat, a cage or a unique realization

**Catalogue claim**

With the specified hydrogen saturation and strict contact bounds, a boat in a nonsingleton component is characterized by sharing three successive bonds with another six-ring. A covering component permits a polynomial test and at most one realization up to all isometries and exchange of hydrogens on one parent. Stronger cutoffs force a two-edge overlap to contain adamantane or the specified 18-carbon bridged iceane cage.

Evidence in snapshot · Written argument

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf)

**Assessment** Candidate classification under explicit contact rules. Known structures and chemical caution deserve equal prominence.

[Balaban, pp. 10–12, especially Figs. 11–14 and the discussion of iceane](https://hrcak.srce.hr/file/205135#page=6) describes assembled diamondoid structures, hydrogen repulsion, and the two chairs and three boats of iceane. The scaffolds and the steric rationale have precedence. [Natarajan et al., §S1](https://journals.iucr.org/e/issues/2008/12/00/ci2727/) also give a real chair–boat example in a substituted analogue. Observed structures may deviate from ideal bond geometry.

Theorem 4 in §11 fixes tetrahedral rays and C–C/C–H lengths of 154/109 pm. Strict squared cutoffs 23,716, 30,361 and 33,856 pm² for the specified CC, CH and HH classes force the third arm exactly in the boat case within nonsingleton components. The polynomial algorithm requires a covering component. Theorem 5 in §12 adds the **stronger** cutoffs CC > 168 pm, CH > 186 pm and HH² > 996872/27 pm², forcing containment of adamantane or a particular bridged 18-carbon core. Treat this as a model-specific implication. The note's equality examples prevent extending it directly to inclusive bounds. Next search mathematical enumerations of constrained diamond and lonsdaleite clusters for equivalent rules on completed rays.

**Next test**

Search completed-ray rules on diamond and lonsdaleite clusters. Keep both cutoffs separate.

## W08

### One-sided bounds force an ideal adamantane cell

**Catalogue claim**

On a tetrahedron with every edge subdivided once, bond lengths at most one and two-step squared spans at least 8/3 force the ideal cell. For arbitrary data let S be four times the squared-bond sum minus the squared two-step-span sum. Each squared bridge deviation from its predicted sum of centred vertices is at most 5S/16, sharply.

Evidence in snapshot · Lean component + Written argument

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf) · [HexagonStress.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/HexagonStress.lean) · [ContactAdamantane.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactAdamantane.lean)

**Assessment** Classical rigidity mechanism. The explicit stress and sharp error estimate deserve separate credit as a worked construction.

[Connelly and Gortler, Theorem 11.1, pp. 864–865](https://pi.math.cornell.edu/~connelly/pdf/10.1007_s00454-015-9670-5.pdf#page=18) give the relevant universal rigidity test for a tensegrity. The note's §13 uses positive weight 4 on the twelve bonds constrained from above and negative weight −1 on the eighteen two-step spans constrained from below. Its sum of squares gives a positive-semidefinite stress of rank six. Indeed, per scalar coordinate the four original values are free and the six bridge values then fixed in the kernel. This is 10−3−1 as required. The six directions of the original tetrahedron's edges rule out a conic at infinity. In coordinates based on three edges from one vertex, a form vanishing on those basis directions and all their pairwise differences has every entry zero. Thus the prior theorem applies once this particular stress is exhibited.

The 5/16 stability coefficient has a short linear algebra explanation. With B the unsigned incidence matrix of K₄ and e the bridge deviations, the energy is eᵀ(2I+BᵀB)e per coordinate. The inverse has constant diagonal 5/16 and its columns attain the bound. This reduces the coefficient to a standard quadratic optimization after the identity is known. Next search explicit cable/strut realizations on incidence graphs of simplices and their line graphs. Avoid presenting this as a new general universal rigidity theorem.

**Next test**

Search tensegrity realizations on simplex incidence graphs for this stress and its quantitative estimate.

[Extension to subdivided complete graphs](../working-notes/geometry.md)

## W09

### A handedness test summing six directed paths

**Catalogue claim**

On the dibarrelane core, a sum of scalar triple products over six graph-defined paths is invariant under relabelling and changes sign under reflection. The ideal model gives zero. The deposited acid 9 coordinates give a nonzero value that keeps its sign through the stated 0.037 Å displacement bound. This is a sufficient test on that geometry.

Evidence in snapshot · Written argument + Finite evidence

[cages-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf)

**Assessment** Established handedness observation and prior formula. The contribution is a graph-specific certificate and a quantitative robustness check.

[Suzuki et al., JOC 79, pp. 2804–2805, Fig. 3 and Table 1](https://doi.org/10.1021/jo5003455) describe the twisted, chiral skeleton in carboxylic acid 9, paired enantiomers in its crystal and the proposed C₂ parent symmetry. [Sidorova et al., Eq. (1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8707344/) already sum scalar triple products of consecutive bond vectors to quantify handedness. The six paths in §14 are selected by the core graph rather than by a single given chain order.

We enumerated the four automorphisms of the thirteen-carbon core. The paths form two orbits, {XAUC, XAWD, XBVC, XBYD} and {XMNC, XPQD}. Summing over both is invariant. We independently read the [deposited CIF](https://doi.org/10.1021/jo5003455.s002), used the note's atom correspondence and summed six augmented four-point determinants in the printed fractional coordinates. The result is 302690361983/100000000000000. The perturbation bound at 0.037 Å is 3.368037036 Å³, below the absolute signal of 3.43769 Å³. This suffices for those coordinates. It does not resolve configurational lifetime, experimental uncertainty or the parent’s actual crystal structure. Next check other graph-invariant torsion sums used for cage helicity before making any methodological priority claim.

**Next test**

Compare graph-invariant torsion sums for cage helicity. Restrict the coordinate result to acid 9.
