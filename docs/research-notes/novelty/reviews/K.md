# K · What an observed table reveals about an integer lattice

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

The local sources for K01–K06 are [Missing lattice classes](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seam-note.pdf) and [One binary decoder](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/one-decoder.pdf). K07–K12 use [What the observed signs cannot determine](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mate-note.pdf). All references to numbered results use the cited PDF versions. Here a sign system means all solutions in signs ±1 of real homogeneous linear equations. A site reports the product of two signs. An unobserved sign may still appear in the equations.

## K01

### A narrow cut cannot separate a smallest failure

**Catalogue claim**

In the fully paired direct model, separate the sign coordinates into connected covariance components. For each of three failures minimized separately, every nontrivial cut splits at least eight sites. A smallest failure on at most ten sites has connected covariance. The three tests concern an odd point whose double lies in the generated lattice, an odd integer point in the span, and a rank gap.

Evidence in snapshot · Lean component + Written argument

[seam-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seam-note.pdf) · [ContactFactorSeam.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactFactorSeam.lean)

**Assessment** Candidate structural bound, conditional on a failure existing.

[Kolountzakis and Matolcsi, Definition 1.1 and §1.2, pp. 1–2](https://arxiv.org/pdf/0810.4338#page=2) give the exact finite-group tiling condition. A unique sum decomposition forces the two set sizes to multiply to the group size. Equating two sums gives the disjoint-difference test. At a cut, prescribed parity and reversal give the particular group of even masks modulo the all-ones vector. These elementary tiling facts explain the additive part of the argument.

The remaining contribution in *Missing lattice classes*, Theorems 1 and 4, concerns the simultaneous lists over **all** internal readings. A sign factor must remain the full set of signs in its real span after the proposed replacement. Ordinary tiling imposes no such closure. The three minimality arguments concern three separately minimized failures. Next check the width-six replacement enumeration and the width-eight deletion step against earlier work on indecomposable sections of a cube. The Lean lemmas start from the additive lists.

**Next test**

Compare width-six replacements and width-eight deletions with indecomposable real cube sections.

## K02

### The same vector space gives the missing classes and the rank gap

**Catalogue claim**

In the bipartite family, select indexing components with even vertex totals on both sides. Subject to the note’s exclusion of selections with total two in either part, this binary space gives the quotient and the affine relations on pinned rows. Its dimension is the real rank minus the binary rank. The sign covariance graph is connected.

Evidence in snapshot · Written argument + Finite evidence

[seam-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seam-note.pdf)

**Assessment** Substantial reduction to signed graph lattices. A more specific contribution is the realization as a complete set of sign solutions.

[Ardila, Castillo and Henley, Lemmas 4.9 and 4.11, pp. 24–25](https://arxiv.org/pdf/1305.6621#page=24) give index two per unbalanced connected component for the relevant loopless signed graph configuration in the integer lattice. Here is a direct comparison with Theorem 5 of *Missing lattice classes*.

1. Pin the first sign positive. Generate the lattice by one row and its half-differences with the other pinned rows. Use the first coordinate to replace these rows by the augmented binary matrix whose first column is one and whose other columns are the negative indicators of the pinned signs. Indeed subtract the first generator's other entries times the first column, then add the reference row's negative indicators times that column, then add the resulting reference row to all remaining rows, taking each half-difference as (reference − other)/2. The operations are integral and reversible.
2. Index the rows by the left and right vertices. The anchor and second internal column give the indicators of the two parts after a column subtraction. The edge columns then become **eᵢ + eⱼ** and **eᵢ − eⱼ** by subtracting the right indicator from each second port.
3. Both signs of each edge generate the even-sum lattice on each connected component. Differences along paths move units and the two signs generate twice a unit. This leaves one binary residue per component. The two part indicators impose exactly the two part-size parity vectors. The column quotient is the dual of their common binary kernel K. Transposing preserves Smith factors, so the original saturated row quotient has exactly dim K factors of order two. Reduction modulo two gives the same rank deficiency.

This explains the arithmetic once the matrix is known. The exclusion of additional sign solutions, the parity test and the connected covariance graph in the constructed model need separate arguments. Next compare signed graph incidence with two extra indicator columns and search for this precise sign realization.

**Next test**

Check previous sign realizations of signed incidence matrices augmented by two indicators.

## K03

### Exactly how large a gap can hide behind binary coverage?

**Catalogue claim**

For h vertices per side, a power of two at least four, the maximum gap in this family is ⌊(2h − 3)/5⌋. A single binary complement gives exact coverage at either internal reading. At h = 64 the 101-edge example has ranks 128 and 103 and 33,554,432 quotient classes.

Evidence in snapshot · Written argument + Finite evidence

[seam-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seam-note.pdf) · [one-decoder.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/one-decoder.pdf)

**Assessment** Candidate sharp extremum for the specified indexing family. Classical zero-sum partitions supply the labels.

[Egawa, *Graph Labelings in Elementary Abelian 2-Groups*, Theorem 2, p. 366 and (1.1), p. 365](https://doi.org/10.3836/tjm/1270042110) gives the needed zero-sum triples, quadruples and quintuples. For h a power of two at least four, partition the h − 1 nonzero labels as follows. In residues 1, 2, 3, 4 modulo five respectively, first request no exceptional sets, two triples, a triple and a quadruple, or one triple. Fill the rest with quintuples. Each quintuple supplies a pair versus a triple and its transpose. The first exceptional triple gives two transposed stars. Place any second exceptional set on both sides of one component. Add the zero block. The number of components is exactly floor((2h − 3)/5) + 2. The vertex sums can be assigned on trees by eliminating leaves.

That theorem supplies a shorter existence argument for part of Theorem 6. It does not impose the ban on selected unions having part size two, maximize the component count minus parity rank, or realize the common binary decoder. The note also gives explicit labels. Next focus on the extremum under the exclusion and on code designs with two simultaneous transversals. The numerical result at h = 64 concerns a real factor and a binary complement. An opposite real system remains open.

**Next test**

Search extremal component partitions under two parity checks with a common binary complement.

## K04

### One decoder can coexist with every rank gap

**Catalogue claim**

At 2h − 3 edges put D = ⌊(2h − 3)/5⌋. Permute the right endpoints of D selected edges. The decoder output for each input, degrees and real rank stay fixed. The lattice quotient is the binary fixed space of the permutation. The gap counts cycles, including fixed points. Port signs can change.

Evidence in snapshot · Written argument + Finite evidence

[one-decoder.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/one-decoder.pdf) · [seam-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seam-note.pdf)

**Assessment** Candidate constrained construction. Cycle counting and degree-preserving switches have well-established precedents.

[Jaume, Pastine and Schvllner, Theorem 5.19 and Corollary 5.20, p. 17](https://arxiv.org/pdf/2004.11164#page=17) prove that a two-edge switch changes the component count by at most one and that all intermediate counts occur among realizations of a fixed degree sequence. Their class permits general graphs. In *One binary decoder*, pp. 3–4, the switched edges have zero labels, all permutations are allowed, and the block partition coarsens along permutation cycles. Two undisturbed components absorb the parity conditions. Thus the free bits are constant on cycles.

The comparison worth pursuing is simultaneous preservation of **every** syndrome and selected exceptional vertex in this bipartite sign construction. Individual signs and the correcting mask may vary. Search next for graph realizations with prescribed weighted vertex sums and invariant coset representatives.

**Next test**

Look for constrained bipartite switches preserving the weighted degrees and label decoder.

## K05

### The least number of edges for each gap

**Catalogue claim**

In the bipartite family the least edge count for gap g is the smallest odd integer at least 2h − g − 2. At h = 64, 101 edges force gap 25, while 125 edges permit every gap from 1 to 25. Uniformly permuting all 25 endpoints gives 26 classes on average.

Evidence in snapshot · Written argument + Finite evidence

[one-decoder.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/one-decoder.pdf)

**Assessment** The average is a classical corollary. The sharp attainable sizes depend on K03–K04.

By [Cauchy–Frobenius, p. 4](https://www.math.columbia.edu/~harris/website/content/2-courses1/mathematics-gu4041-spring-2020/cauchy-frobenius-burnside_theorem.pdf#page=4), the mean size of the fixed set equals the number of orbits. Apply this to all binary strings of length D under permutations. Weight labels the D + 1 orbits, giving 26 when D = 25. The general component interval precedent is [Jaume et al., Corollary 5.20](https://arxiv.org/pdf/2004.11164#page=17).

A graph on 2h vertices with C components needs at least 2h − C edges. Since C is at most the gap plus two, this yields the claimed lower bound after odd rounding. The part specific to *One binary decoder*, p. 5, is attaining every allowed gap from 2h − e − 2 to D at each stated odd width while retaining the decoder at that width. Check earlier extremal graph problems with the same parity-restricted component sizes. The mean should be credited as an application.

**Next test**

Compare the simultaneous attainability claim with parity-constrained degree realizations.

## K06

### What would the opposite real equations need to hide?

**Catalogue claim**

For the specified sharp constructions, no opposite real factor on the exposed ports alone can work. With extra internal sites it must itself fail the first parity test. For h ≥ 8 the number of internal sites k obeys 2ᵏ ≥ max(h/2, h − ν), where ν is the indexing graph’s maximum matching size.

Evidence in snapshot · Written argument

[seam-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seam-note.pdf)

**Assessment** Candidate quantitative strengthening of standard Fourier and polynomial arguments.

[Kolountzakis and Matolcsi, §1.2, equations (1)–(2)](https://arxiv.org/pdf/0810.4338#page=2) show why each nontrivial character vanishes on at least one tiling factor. [Boros, Crama and Rodríguez-Heck, Theorem 5, equation (14), pp. 10–11](https://or.rwth-aachen.de/files/research/publications/article_quadrat_bounds%20ORBI.pdf#page=10) eliminate binary witnesses by multiplying over every possible setting.

Theorem 7 in *Missing lattice classes* evaluates the first factor at **two** separately fixed internal readings. A nonzero moment on the opposite side needs exactly h/2 odd-degree vertices in each part. Their edge-cover cost δ is at least max(h/2, h − ν), where ν is maximum matching size. Testing the vanishing polynomial against whole port pairs preserves the marked edges. That step yields 2ᵏ ≥ δ for h ≥ 8. The separate exclusion at h = 4 and the required parity failure use other arguments. Next compare Fourier bounds on orthogonal arrays with polynomial vanishing under constrained edge supports.

**Next test**

Check orthogonal-array polynomial bounds with constrained boundary supports.

## K07

### All finite abelian groups with identical observed columns

**Catalogue claim**

Allow hidden arms in the real sign model. For any finite collection of finite abelian groups, each can occur as the entire quotient with the observed sign columns, positions and row labels held fixed. Total parity and two observed parity characters can be prescribed independently. Worst-case size grows logarithmically in the largest group order.

Evidence in snapshot · Written argument + Finite evidence

[mate-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mate-note.pdf)

**Assessment** Strong candidate for the simultaneous construction. The group presentation and logarithmic matrix size have precedents.

[Newman, §3, p. 5](https://arxiv.org/pdf/1707.09271#page=5) uses binary expansion and repeated doubling to present arbitrary cyclic torsion. A closer comparison follows from [Shah, Lemma 2.3, §3 and Theorem 3.3, pp. 3–5](https://arxiv.org/pdf/2006.04701#page=3). His construction gives **more than the determinant**. Before choosing the first row, taking that row to be the first unit vector yields determinant ±1. Thus the other rows retain a unit minor of codimension one under every first-row choice. Smith normal form makes the resulting cokernel cyclic of the chosen order. Block sums realize any finite abelian group with a binary matrix of logarithmic size. This is a deduction from Shah's construction.

Theorem 1 of *What the observed signs cannot determine* adds three prescribed parity characters, two observation layouts differing by one pair, identical individual observed columns across a finite family, a connected covariance graph and exclusion of accidental sign solutions. Hidden arms are allowed. The logarithmic lower bound is worst-case, witnessed by elementary binary groups. Next seek simultaneous realization with marked characters in arithmetic matroids and exact binary sections.

**Next test**

Search marked arithmetic matroids and binary sections prescribing both observed characters.

## K08

### Binary simplices with only their own vertices in the cube

**Catalogue claim**

The pinned rows give a binary simplex with any prescribed finite abelian edge quotient. Its entire affine span meets the binary cube exactly in the vertices. The ambient dimension can exceed the dimension of the simplex.

Evidence in snapshot · Written argument

[mate-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mate-note.pdf)

**Assessment** The stronger condition on the entire affine span is the priority question.

[Batyrev and Hofscheier, Theorem 2.3, p. 7](https://arxiv.org/pdf/1309.5312#page=7) classify lattice simplices using their associated embedded finite groups. [Shah's construction, Lemma 2.3 and Theorem 3.3](https://arxiv.org/pdf/2006.04701#page=3) already supplies binary simplices with arbitrary edge group by the block argument in K07. Use zero and the columns of the square matrix as vertices. Every cube vertex is extreme in the cube, so no other binary point lies in their convex hull.

But that square construction spans the entire ambient space. In §4 of the observation note, the affine span itself meets the cube in just the prescribed vertices, with higher ambient dimension allowed. Next search for cubical sections with exactly affinely independent vertices and prescribed Smith factors. The abstract finite group alone does not specify an embedded simplex.

**Next test**

Check cubic sections consisting solely of affinely independent vertices with prescribed Smith factors.

## K09

### The exact cost of a law on selected sites

**Catalogue claim**

Record both signs at each of m sites with at least one further site and allow unpaired arms. Exactly the reversal-invariant dyadic laws with jointly uniform pair products occur. If the least common denominator is 2^q, the minimum total site count is q. The note gives sufficient conditions to prescribe the hidden group at that minimum.

Evidence in snapshot · Written argument + Finite evidence

[mate-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mate-note.pdf)

**Assessment** A standard probability count plus a model-specific realization. The strongest residual claim is retaining the group at minimum size.

[Saad et al., Theorem 2.9 and Example 2.10, pp. 8–9](https://arxiv.org/pdf/2001.04555#page=8) discuss Knuth–Yao trees and terminating binary probabilities. The count here is simpler than expected-bit optimization. A table on 2ᵠ equiprobable inputs has masses in multiples of 2⁻ᑫ, and every such histogram can be realized by allocation. Condition on m uniformly distributed pair products, then identify opposite outcomes. Each orbit needs 2ᵠ times the mass of one orientation in a pool of 2^(q − m − 1) selector words.

Theorem 5 of the observation note implements these allocations in a full sign section with unpaired coordinates. Theorem 6 simultaneously prescribes the hidden arithmetic at q sites if q ≥ 11 and the padded presentation size b ≤ 2^(q − 1)/128. It is an existence proof. Next check constructions of orthogonal arrays with prescribed marginals and integral lattice data. These conclusions require a proper subset of sites.

**Next test**

Search orthogonal arrays with specified marginals and hidden lattice invariants.

## K10

### A basis made of differences of disjoint pairs

**Catalogue claim**

For d labels affinely spanning r binary dimensions, repetitions allowed, d ≥ 2r + 1 guarantees r disjoint pairs whose differences form a basis. At d = 2r with r positive, this holds exactly when the sum of all labels is nonzero. The latter boundary is a written proof.

Evidence in snapshot · Lean component + Written argument

[mate-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mate-note.pdf) · [ContactPairExchange.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactPairExchange.lean)

**Assessment** Direct corollary of a 2023 coding theorem, including the exact boundary and repeated labels.

[Li, Shi and Ling, Theorem 3.4, p. 6](https://arxiv.org/pdf/2312.09482#page=6) characterize when one of two binary codes of equal dimension can be permuted so its dual complements the other. Here is the specialization.

1. Let F be the r by d label matrix. Its row code C has dimension r and excludes the all-ones word because the labels span affinely. Repetitions cause no problem.
2. Let H have as rows r disjoint pair indicators on d coordinates, and call its row code B. Permuting the columns chooses any r disjoint pairs. The columns of F times the transpose of the permuted H are the required differences. They form a basis exactly when C intersects the permuted dual of B trivially.
3. The first forbidden all-ones intersection is impossible since C excludes that word. The other occurs exactly when B contains the all-ones word and F annihilates it. This happens precisely at d = 2r with zero total label sum.

This recovers all of Theorem 2, p. 6, of the observation note. Its short exchange argument and Lean formalization for d ≥ 2r + 1 have independent value. Cite the earlier theorem before presenting either proof.

**Next test**

Cite the prior theorem, distinguishing the short exchange proof and formalized d ≥ 2r + 1 case.

## K11

### Four exposed signs control arbitrary codes and distributions

**Catalogue claim**

The four-port problem B₄ asks for a real homogeneous system with four exposed signs and one internal signing for each compatible prescription of exposed signs and internal pair products. Its existence is equivalent to realizing all eligible fixed binary code directions up to translation, or every reversal-invariant dyadic law on distinct positions under full pairing. A three-site test law already suffices.

Evidence in snapshot · Written argument

[mate-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mate-note.pdf)

**Assessment** Candidate equivalence with a genuinely stronger pairing requirement. K10 is available as prior art.

[Lagerkvist and Nordh, Theorem 17 and the complement-invariant case, p. 10](https://arxiv.org/pdf/1906.07031#page=10) cover unique existential definitions for certain Boolean constraint languages. Auxiliary variables there may remain internal to the formula. The observation note requires **each** auxiliary sign to occupy a site whose product is itself prescribed independently under total parity.

In Theorems 3–4 the reverse reduction uses K10 to recover orientation bits, assuming that all internal readings have translates of one common code direction containing the all-ones word inside the even code. A direction of dimension greater than half the width suffices. Translations may vary. The marginal formulation uses distinct arm positions, and the three-site test recovers a branch from repeated values at separate positions. Next check unique-extension gadgets with externally prescribed pair products. Standard existential universality alone cannot discharge that requirement.

**Next test**

Compare gadgets with prescribed auxiliary products and varying translations.

## K12

### Can a fully paired real system realize the four ports?

**Catalogue claim**

A positive answer to B₄ would let every finite abelian group occur as a direct summand of a fully paired quotient. A separate five-edge analysis excludes a complement with just one internal site. Neither the binary decoder nor a construction with hidden arms settles B₄.

Evidence in snapshot · Written argument

[mate-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mate-note.pdf) · [seam-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seam-note.pdf) · [centers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/centers-note.pdf)

**Assessment** Open question. No claim of a solution.

The [observation note, pp. 6–8 and 11–13](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mate-note.pdf) distinguishes B₄ from an opposite system for one particular five-edge example. Its one-internal-site exclusion addresses that example. The [centers note, Theorems 7–8](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/centers-note.pdf) imposes additional conditional restrictions. [Boros et al., Theorem 11, p. 17](https://or.rwth-aachen.de/files/research/publications/article_quadrat_bounds%20ORBI.pdf#page=17) encode ordinary parity by minimizing a square over free bits. The four-port problem requires one homogeneous system to work for every internal product word, with exactly one internal signing at each compatible prescription.

A successful construction would yield the prescribed group as a direct summand, potentially with another summand. The next test is whether one set of real coefficients can serve all the parity sections as each internal pair switches between its coefficient sum and difference. An impossibility result would need every finite internal size.

**Next test**

Seek a uniform obstruction or one real coefficient system working under every sum and difference choice.
