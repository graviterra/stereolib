# A · How many hidden signs a real equation needs

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

The project sources are [Pairwise measurements](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-note.pdf), [Hidden signs for parity](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/centers-note.pdf), [When 64 sign words give 92 solutions](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/triples-note.pdf), [Residue lifts](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf) and [Length graphs](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/lengths-note.pdf). Unless specified, an exact representation accepts a visible sign word exactly when some assignment of auxiliary signs satisfies the real affine equations. Uniqueness asks for one such assignment per accepted word.

## A01

### When covariance recovers an entire finite table

**Catalogue claim**

For all points of a known finite product satisfying real affine equations, the mean plus the covariance image recovers the affine hull. Intersect it with the product to recover the table. Under uniform sampling, connected components of the nonzero cross-covariance graph give the finest independent factors.

Evidence in snapshot · Written argument

[joint-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-note.pdf)

**Assessment** Elementary consequence of standard linear algebra, with an important hypothesis for applications.

[Wainwright and Jordan, §3.2 and proof of Proposition 3.1, equation (3.41b)](https://www.cs.columbia.edu/~blei/fogm/2023F/readings/WainwrightJordan2008.pdf) relate constant linear statistics, variance and degeneracy of the covariance matrix. For positive mass at every support point, the kernel consists precisely of linear forms constant on the support. The covariance image is the orthogonal complement of this kernel. Translating by the mean gives the affine hull.

The project assumes the support contains **every** point of a known finite product satisfying the equations. Intersecting the recovered hull with that product recovers precisely the support. A zero cross block splits the image and therefore the support. Uniform sampling gives the converse. This does not extend to an arbitrary projection, as the three-bit even-parity distribution shows. Treat Theorem 1 as a useful lemma. Check prior applications to the sign-change group separately.

**Next test**

Check prior applications of this recovery to sign-change orbits.

## A02

### The minimum cost of one parity constraint

**Catalogue claim**

For n ≥ 3 visible signs with prescribed product, the minimum number of auxiliary bits is ⌈log₂ ⌈n/2⌉⌉ even with unique witnesses. At the minimum every equation is a multiple of one scalar equation. Visible columns of rational rank d ≥ 2 require at least 2^(d − 2)(n − d + 2) settings, with sharpness for settings used.

Evidence in snapshot · Written argument + Finite evidence

[joint-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-note.pdf)

**Assessment** The exact minimum, including a construction with unique witnesses, follows from earlier work. Rigidity and rational rank deserve separate review.

A generic scalar combination preserves any finite family of real affine constraints on the joint cube. Fix each used hidden setting in turn. The resulting hyperplanes cover exactly the selected parity class. [Venkitesh, Theorem 1.5(b), p. 4](https://arxiv.org/pdf/2107.10385#page=4) gives a minimum of ceil(n/2) hyperplanes. To see the specialization, switch one input if needed so that even n requests odd weights. There are ceil(n/2) allowed layers and they omit at least one endpoint, so the correction term is zero. Thus m hidden bits require 2ᵐ ≥ ceil(n/2).

[Boros, Crama and Rodríguez-Heck, Theorem 11, equations (26)–(27), p. 17](https://or.rwth-aachen.de/files/research/publications/article_quadrat_bounds%20ORBI.pdf#page=17) use a square of one affine expression attaining zero exactly on the desired parity layer after minimization. Each zero fixes the auxiliary binary digits uniquely. Their Theorem 5, equation (14), also gives a direct lower-bound method. Multiply a sum of squares of the equations over the 2ᵐ auxiliary settings. The product vanishes on the legal class and is positive on its complement, so the top multilinear coefficient cannot cancel. Degree gives 2^(m+1) ≥ n. The upper and lower bounds match.

The remaining questions in *Pairwise measurements*, pp. 3–5, concern the form of **every** minimum representation, rational rank d forcing at least 2^(d−2)(n − d + 2) settings, and what happens to unused scores. Check parity-restricted subset-sum bounds at prescribed rank. A setting count and the size of an allocated bit register are different quantities.

**Next test**

Compare rank-sensitive restricted subset sums and classifications of optimal hyperplane covers.

## A03

### A counter bit can be invisible to every visible sign

**Catalogue claim**

For the note’s canonical counter and uniform sampling of accepted words, bit j starting at zero has zero covariance with every visible sign exactly at n congruent to 2^(j + 1) modulo 2^(j + 2). One such bit occurs at each even length that is not a power of two. The full covariance graph is connected.

Evidence in snapshot · Written argument + Finite evidence

[joint-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-note.pdf)

**Assessment** Classical walk identity explains the congruence. The application to this particular parity counter remains a separate question.

Theorem 3 in *Pairwise measurements* reduces covariance to a difference of two binomial sums. Put L = 2^(j+1), N = n − 2, c = 2 − δ with δ = 1 for even n and 0 otherwise. Let B(r) sum the order-N binomial coefficients at indices congruent to r modulo 2L. The relevant difference is B(L − c) − B(−c).

[Takács, *Remarks on Random Walk Problems* (1957), Theorem 5, equation (13), p. 177](https://real.mtak.hu/200677/1/cut_MATKUTINT_2_3_-_4_1957_pp175_-_182.pdf#page=3) gives a direct alternative proof. Start a unit walk at zero with absorbing barriers ±L. Choose the representative x of 2(L − c) − N modulo 2L in [−L, L). The two residue classes of displacements differ by 2L modulo 4L. Reflecting the second class about zero gives precisely the two image sums in (13), up to interchange. For interior x the absolute difference equals the number of surviving N-step walks ending at x. Since L < n, N ≥ L − 1. A walk of the correct parity exists at every such interior x by taking spare two-step excursions at the origin. Equality therefore occurs only at the barrier, where the sums match by reflection.

This is exactly n ≡ L modulo 2L for even n, with no odd solution. An independent integer check compared direct covariances, binomial sums and walk counts for all 1,538 active counter-bit cases over 3 ≤ n ≤ 256. Next look for this particular application under first-order Walsh coefficients of weight digits conditioned on parity.

**Next test**

Check first-order Walsh coefficients of weight digits conditional on parity.

## A04

### The first price of unique witnesses

**Catalogue claim**

Among nonempty binary affine relations, the first difference in the two minimum bit budgets occurs at eight visible signs. Up to switches and permutations the products on disjoint blocks of sizes 2, 3 and 3 must agree. Existence costs three hidden signs and uniqueness costs four. The census finds 1,120 such relations out of 7,866,259 at eight signs.

Evidence in snapshot · Written argument + Finite evidence

[centers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/centers-note.pdf) · [triples-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/triples-note.pdf)

**Assessment** Strong candidate for a sharp result in the stated equation model.

[Lagerkvist and Nordh, Theorem 17, p. 10](https://arxiv.org/pdf/1906.07031#page=10) study when a Boolean relation can be defined with unique existential witnesses. They do not optimize the number of real-affine auxiliary signs here. [Gocht and Nordström, §4, equations (4.15)–(4.17)](https://arxiv.org/pdf/2209.12185#page=13) show how parity encodings use auxiliary variables. Sharing those variables while preserving uniqueness is a stronger optimization problem.

Theorem 5 and Corollary 1 of *Hidden signs for parity* classify the first exception. The three block products of sizes 2, 3 and 3 must agree. Three hidden signs suffice for existence, while four are needed for uniqueness. Independent arithmetic checks give 417,199 binary subspaces in dimension eight and 7,866,259 nonempty affine translates by summing Gaussian binomial coefficients with translation factors. Choosing the pair and unordered triples gives 280 directions. Four translates yield 1,120 exceptions. The counts check the census arithmetic. Necessity over all real coefficients relies on the classification and the separate argument in A08. Next compare minimization of parsimonious encodings, holding the allowed equations and visible coordinates fixed.

**Next test**

Search minimum parsimonious encodings preserving equations and visible coordinates.

## A05

### Bounding the search for a hidden representation

**Catalogue claim**

The note classifies the possible reduced codes through three hidden signs. For a lift using m ≥ 1 hidden signs, reduction leaves fewer than 15 times 2ᵐ essential visible coordinates. This gives a finite decision procedure in principle. The constructor implements the small cases and may leave larger minima unresolved.

Evidence in snapshot · Written argument + Finite evidence

[centers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/centers-note.pdf)

**Assessment** Candidate structural bound and small-budget classification. The finite search once the input is fixed is elementary.

[Randriambololona, §1, pp. 3–4](https://arxiv.org/pdf/1312.0022#page=3) develops the coordinatewise product of linear codes. *Hidden signs for parity*, Theorem 1, uses this operation modulo the visible code D. Its key additional implication is that the change in any chosen hidden witness along a visible direction w determines the coset of the coordinatewise product of w and x modulo D. This follows by recombining stationary and changed signs within the real affine equations.

Theorems 2–5 bound the resulting ranks, reduce away free or coincident positions and bound essential length by less than 15 times 2ᵐ for m ≥ 1. A finite decision test at **fixed input length** already follows by choosing a witness per word and checking the resulting affine span on the finite cube. The uniform reduction to bounded essential length and the complete list through m = 3 merit the priority search. Check code products modulo the original code and lower bounds for exact threshold circuits with shared hidden digits.

**Next test**

Look for exact-lift lower bounds using product codes modulo the original code.

## A06

### Identical group and decoder, different costs of testing parity

**Catalogue claim**

With D marked endpoints in the permutation family and g cycles, consider the masks having even sum on each cycle. The least hidden cost over those permutations is ⌈log₂ max(1, 1 + ⌈D/2⌉ − g)⌉. For D ≤ 3g + 3 all integers up to ⌊(D − g)/2⌋ from that minimum occur and none higher. At D = 25 and g = 19 the costs are 0, 1, 2 and 3.

Evidence in snapshot · Written argument + Finite evidence

[centers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/centers-note.pdf) · [one-decoder.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/one-decoder.pdf)

**Assessment** Candidate sharp range for a coordinate-sensitive cost. One-check counters and permutation counting are established.

[Theorem 11 of Boros et al.](https://or.rwth-aachen.de/files/research/publications/article_quadrat_bounds%20ORBI.pdf#page=17) gives the single-cycle construction after switching parity. The orthogonal space to vectors constant along permutation cycles consists of masks even on each cycle. Summing separate counters gives an upper bound. It does not alone prove optimality when auxiliary signs may be shared.

Theorem 6 of *Hidden signs for parity* combines a chain lower bound with a derivative obstruction for short cycles and a transfer of one position at a time. It proves the minimum for all D, g and all intermediate costs through D ≤ 3g + 3. At D = 25, g = 19 the four examples replace pairs of transpositions by one triple and one fixed point successively, giving costs 0 through 3. An independent arithmetic check of the interval construction covered 3,530 admissible pairs through D = 100. The abstract group is fixed while its embedding in the marked coordinates changes. Next compare shared encodings of disjoint parity checks, especially at greater lengths.

**Next test**

Compare optimal simultaneous encodings of disjoint parity checks.

## A07

### Twelve smaller parity tests restrict one four-port table

**Catalogue claim**

In the abstract four-port model, if all twelve middle sections pass the first denominator test, at least twelve of sixteen two-pattern sections have strictly smaller binary excess. All exceptions have a common direction. An abstract example passes all middle tests and has an odd point in the combined table.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[centers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/centers-note.pdf) · [ContactPortCenters.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactPortCenters.lean)

**Assessment** Candidate conditional bound on a finite table, distinct from existence of a real system.

[Haah, Definition III.1, p. 9](https://arxiv.org/pdf/1709.08658#page=9) develops binary weights with odd integer coefficients modulo powers of two. After switching one accepted row to all positive, a zero sign score modulo eight forces its weighted negative indicators to vanish modulo four. Here the tested lists can be nonlinear. Extending a test to their full binary span would require extra justification.

Theorems 7–8 of *Hidden signs for parity* concern the interaction among twelve tests. At least twelve of sixteen smaller sections reduce the excess and every equality case has the same direction. The sharp abstract example cannot be a real four-port system, as explained on p. 19. The Lean checks start at the compatibility equation. Next compare simultaneous weighted divisibility tests on nonlinear sections and verify the necessity of real-span closure independently of the finite census.

**Next test**

Check weighted divisibility over nonlinear sections with closure in the real span.

## A08

### The 28 extra witnesses are unavoidable

**Catalogue claim**

For k disjoint triples with equal products, k hidden signs suffice and are necessary for k ≥ 2. For 3 ≤ k ≤ 6 every minimum system gives the same joint solutions up to the allowed relabellings and switches. Unique witnesses cost one more. With one sign pinned there are 4ᵏ words and 1 + 3ᵏ doubles, giving 92 solutions over 64 words at k = 3.

Evidence in snapshot · Written argument + Finite evidence

[triples-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/triples-note.pdf) · [centers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/centers-note.pdf)

**Assessment** Strong candidate for a rigidity theorem. The count for one chosen equation is elementary.

For a block of three signs, the standard equation subtracts twice a hidden sign from the block sum. The common residual may have two values exactly when every block is in its distinguished state or each avoids that state. On a product layer that gives 1 + 3ᵏ double witnesses out of 4ᵏ words. Direct enumeration of the standard form on both layers gave 28, 82, 244 and 730 double witnesses per layer at k = 3, 4, 5 and 6 respectively. With one sign pinned at k = 3 the counts are 36 singles and 28 doubles, hence 92 joint solutions.

[Gocht and Nordström, equations (4.15)–(4.17)](https://arxiv.org/pdf/2209.12185#page=13) give parity encodings. [Ciprietti and Glaudo, Theorem 1.1, p. 3](https://arxiv.org/pdf/2301.04635#page=3) imply recovery from the complete subset-sum multiset over the reals up to the allowed zero-sum sign changes. These tools do not force a minimum representation to have the stated multiset. Theorem 1 of *When 64 sign words give 92 solutions* proves that forcing step for 3 ≤ k ≤ 6. The minimum for existence is k for every k ≥ 2. At k = 2 uniqueness already costs two. Next target the rigidity step, including the independent collision estimates on pp. 4–6.

**Next test**

Verify the collision estimates used to force multiplicities.

## A09

### Recovering projected counts from repeated witnesses

**Catalogue claim**

The shared residual construction counts witnesses by an interval of integer shifts even for overlapping or repeated positions. Reciprocal weights recover counts under visible filters. For the pinned three-triple example, summing 16 switched counts and dividing by 23 works. Sixteen is minimal under the specified nonnegative averaging rule.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[triples-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/triples-note.pdf) · [ContactSharedResidual.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSharedResidual.lean)

**Assessment** Standard normalization and orthogonal arrays account for much of the result. The particular multiplicity formula and orientation problem remain model-specific.

For any finite projection, assigning each witness the reciprocal of its fiber size gives one per projected word. In Theorem 3 of the triples note every pair of witnesses differs by a common shift of all counter digits. Intersecting their allowed intervals gives exactly 1 + min qᵢ + min(bᵢ − qᵢ) choices. Multiplying weights across constraints works with private auxiliary variables and filters on the visible variables.

[Martin and Tanaka, Example 8.2, p. 22](https://arxiv.org/pdf/0811.2475#page=22) identify orthogonal arrays as designs in the Hamming scheme. Here the ambiguity matrix is I plus the kth tensor power of J − I on four symbols. Its eigenvalues are 1 + (−1)ʲ3^(k−j), so for even k only uniform weighting works. For odd k the only freedom has full interaction order. All projections onto k − 1 coordinates must therefore be uniform, forcing support at least 4^(k−1). The sum-zero array modulo four attains that size. We independently counted seven duplications for each word across the sixteen orientations at k = 3, giving the divisor 23. Check earlier designs for radii zero and k and keep the fixed filter-independent averaging restriction explicit.

**Next test**

Check weighted designs for distances zero and k with filter-independent averaging.

## A10

### Convex constraints force the same residual

**Catalogue claim**

For independent signs in disjoint blocks of any lengths, a convex residual constraint containing both canonical constant vectors and projecting exactly to equal products forces equality of the accepted residuals. The overlap case requires closure of the attainable set. Lean checks supporting descent and equality lemmas.

Evidence in snapshot · Lean component + Written argument

[reslift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf) · [ContactResidueDescent.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactResidueDescent.lean)

**Assessment** Elementary midpoint descent with an application to the attainable residuals.

[Korneenko and Metelskii, Theorems 1–2, p. 96](https://link.springer.com/content/pdf/10.1007/BF02573965.pdf#page=2) use congruent lattice points to obtain integral intermediate points. Here an even simpler argument works. Take an accepted vector t with common coordinate parity. Average it with the zero or one vector matching that parity. The result is integral and feasible, and every coordinate difference has halved. Iteration forces all original differences to vanish.

The model input to Corollary 1 of *Residue lifts*, p. 6, is that independent blocks fill an integer box after rescaling, with both constant anchors available. For shared positions the actual attainable set can lose midpoint closure. For example, (0,0), (1,1), (0,2) have common parity coordinatewise within each vector but lack (0,1). Retain the short argument as a consequence and check the closure of any proposed generalization.

**Next test**

Check midpoint closure before extending to overlapping blocks.

## A11

### Rigidity from a graph of coefficient lengths

**Catalogue claim**

For k ≥ 3 disjoint triples and a scalar lift with k hidden signs, choose two coefficient magnitudes a and b per block. Connect their absolute difference to their sum. A connected graph forces the standard joint solutions. Exactly two positive tree components with no zero component are impossible.

Evidence in snapshot · Written argument + Finite evidence

[lengths-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/lengths-note.pdf) · [triples-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/triples-note.pdf)

**Assessment** Candidate reduction using known parity subgraphs and subset-sum reconstruction.

The [standard T-join criterion, Proposition 1.27, p. 14](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FC199DCFF550954A0A77863F2DBFE178/9781009445412c1_1-21.pdf/introduction.pdf#page=14) realizes prescribed odd vertices exactly when each connected component contains an even number of them. [Ciprietti and Glaudo, Theorem 1.1](https://arxiv.org/pdf/2301.04635#page=3) gives the subset-sum reconstruction step once multiplicities have been recovered.

*Length graphs* connects each absolute difference of two selected magnitudes to their sum, with a prescribed alternative edge through zero when compression is possible. Its Theorem 1 turns a parity subgraph into actual signed contributions using at most two positions per block. This forbids proper cycles and forces the standard witnesses whenever at most one component avoids zero. Theorem 2 excludes precisely two positive trees without any other component. Next compare signed demand constructions with bounded local support and inverse subset-sum results using both legal and forbidden scores.

**Next test**

Compare bounded-support signed demands and inverse sum problems with forbidden scores.

## A12

### Do all larger minimum lifts have the standard witnesses?

**Catalogue claim**

For more than six disjoint triples, the rigidity proof covers lifts with at most five exceptional blocks under the specified within-block equality, plus the graph cases in the companion note. General rigidity at the minimum budget remains open.

Evidence in snapshot · Written argument

[triples-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/triples-note.pdf) · [lengths-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/lengths-note.pdf)

**Assessment** Open. Available inverse results do not supply the necessary uniform statement.

[Nguyen and Vu, Theorem 2.1, p. 6](https://arxiv.org/pdf/1004.3967#page=6) extract additive structure when the largest atom of an independent signed sum is at least inverse-polynomial. The triple problem uses correlated block choices and an exponential score capacity. A support bound of 2ᵏ by itself only forces an atom of size at least 2⁻ᵏ. The theorem therefore cannot simply be applied at growing k.

The triples note covers at most five blocks failing condition (T2a) for some exact scalar combination, plus the unrestricted cases through six. The length-graph criterion covers additional systems. The thirteen-block example meets a collision threshold but has far too many scores to be an exact lift. Next search among disconnected graphs surviving every allowed pair choice, beginning with k = 7 and at least six failures of (T2a). A surviving graph still requires a compatible real equation.

**Next test**

Search seven-block disconnected graphs with at least six failures of condition T2a under every exact scalar combination.
