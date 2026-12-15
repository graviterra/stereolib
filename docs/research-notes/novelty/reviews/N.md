# N · Predicting signs and recognizing binary carries

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## N01

### A gap in attainable agreement rates

**Catalogue claim**

For full real sign systems with a unique hidden correction, agreement strictly above 9/16 is 5/8, 3/4 or 1. The imperfect cases reduce to one point, three points in a plane or a six-point circuit after dropping free coordinates. The threshold itself is attainable in the general model.

Evidence in snapshot · Written argument + Finite evidence

[tennext-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/tennext-note.pdf)

**Assessment** Known fractions in a related cube problem. The unique-correction model and the classification of exceptional sets are distinct candidates.

[Groenland and Johnston, Theorem 1, p. 2](https://arxiv.org/pdf/1810.02729#page=2) give the possible large sizes of intersections of a real k-plane with a Boolean cube. Dividing by 2ᵏ, the only fractions strictly above 9/16 in their list for k ≥ 6 are already 5/8, 3/4 and 1. In [project Theorem 3, pp. 8–9](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/tennext-note.pdf), the denominator instead counts a **binary** prediction space U. Its sign coordinates can be different parity characters of the same input. Their real span can have dimension larger than the binary input dimension. A direct invocation of the real-plane theorem needs an additional reduction.

The stronger project conclusions identify a point, three points in a plane, or a six-point affine circuit after removing free directions. The threshold example shares two signs among three majority equations, giving agreement 1/2 + 1/16. Its scope is the general sign model. Check whether the active-column argument can be shortened through the earlier structural lemmas while preserving the case where U has real rank excess.

**Next test**

Check whether earlier structural lemmas apply when the real span is larger.

## N02

### A bound from splitting a prediction mask

**Catalogue claim**

For any prediction-space mask inducing binary rank excess r across its cut, agreement α satisfies 2α − 1 ≤ 2⁻ʳ. Recombining two solutions uses completeness of the sign table and uniqueness of the correction.

Evidence in snapshot · Written argument

[tennext-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/tennext-note.pdf)

**Assessment** Classical rank parameter with a candidate new inequality under strong reconstruction hypotheses.

[Kashyap, §2, p. 4](https://ece.iisc.ac.in/~nkashyap/Papers/pathwidth.pdf#page=4) writes the matroid connectivity function as the two restriction ranks minus total rank. Applied to a generator matrix of U on the two sides of a mask u, this equals the rank of coordinatewise multiplication by u modulo U. [Project Lemma 2, p. 5](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/tennext-note.pdf) claims 2α−1 ≤ 2⁻ʳ for agreement α. Its additional step is that half-sums and differences permit mixing the two sides of successful translated pairs, while unique projection charges resulting outside solutions to mutually distinct failures. Verify both of those requirements. A generic code cut has neither one. Above 9/16, the strict inequality 2α−1 > 1/8 then gives r ≤ 2.

**Next test**

Check both injections of mixed solutions into failures.

## N03

### One affine half forces the cycle

**Catalogue claim**

Through four hidden bits in the fully paired direct model, correctness on a reading hyperplane alone forces a cycle at arbitrary length. The size of a subset alone is not the hypothesis.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[halfcover-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/halfcover-note.pdf) · [ContactCellDiameter.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactCellDiameter.lean)

**Assessment** Specialized implication with a finite exclusion requiring independent verification.

A map affine on a hyperplane has vanishing four-point sums there. [Li et al., p. 2](https://arxiv.org/pdf/2006.01941#page=2) use such vanishing flats for vectorial functions, without paired real sign equations. [Project Theorem 1, p. 2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/halfcover-note.pdf) assumes every even reading occurs exactly once modulo global reversal, no odd one occurs, and one sign has been pinned. With at most four hidden bits it concludes a cycle. General flat counting cannot supply that implication. Reconstruct the reduction to partitions, particularly why the last 96 systems force extra sign solutions. An arbitrary half of the inputs need not be affine.

**Next test**

Regenerate the final 96 systems and count all forced sign solutions.

## N04

### Recovering weights from cell sums

**Catalogue claim**

Replace free signs by zero in each cell of a subcube partition. Under uniform vertex weighting the coordinates are orthogonal and the active weight is half the difference between the corresponding conditional means. A diameter bound follows.

Evidence in snapshot · Lean component + Written argument

[halfcover-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/halfcover-note.pdf) · [ContactCellDiameter.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactCellDiameter.lean)

**Assessment** Elementary conditional-expectation identity. Low priority as independent mathematics.

Use the orthogonality of parity characters in [O’Donnell, Theorem 1.5](https://arxiv.org/pdf/2105.10386#page=24). Conditional on a partition cell, each free sign is unbiased and independent of the other free signs. Thus the conditional means uᵢ satisfy E[uᵢuⱼ] = 0 for i ≠ j and E[uᵢ²] = Pr(i fixed). For C = Σuᵢwᵢ, divide E[Cuᵢ] by the latter probability. Equal positive and negative masses give half the difference of the conditional means, placing wᵢ in half the difference body of the cell-sum hull as in [project Theorem 2, p. 6](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/halfcover-note.pdf). Verify that vertex weighting and positive activity are retained in every use.

**Next test**

Verify vertex weighting and exclude inactive coordinates when dividing.

## N05

### Six failures require seven hidden dimensions

**Catalogue claim**

In the fully paired model a six-point affine circuit of failed predictions times free coordinates needs at least seven hidden dimensions. Through four, agreement strictly over 9/16 forces a cycle and perfect prediction.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[sixcircuit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixcircuit-note.pdf) · [halfcover-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/halfcover-note.pdf) · [ContactCircuitRank.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactCircuitRank.lean) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#when-prediction-forces-a-cycle)

**Assessment** Candidate obstruction for the fully paired model, conditional on the preceding reduction.

The real-plane counts in [Groenland and Johnston, Theorem 1](https://arxiv.org/pdf/1810.02729#page=2) concern cardinalities. [Project Theorems 1–2, p. 2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixcircuit-note.pdf) start from six active groups with equal absolute totals. Of the 32 odd six-bit strings, 20 are balanced and the other 12 give six minority positions up to complement. This explains 5/8. The substantive additional conclusion is the lower bound of seven on the hidden dimension if these failures occur in the fully paired setting. Check the rank and cross-intersection arguments for the correction masks. Existence at seven and attainment of 9/16 in that model remain separate questions.

**Next test**

Audit correction-mask ranks and cross-intersections. Attainment remains open.

## N06

### Two parity phases require seven hidden dimensions

**Catalogue claim**

Given a correct affine half in the fully paired model, different odd cycles at two maximal ordinary split sets require at least seven hidden bits. The proof includes an exclusion on six to eight active ordinary positions.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[phasecover-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/phasecover-note.pdf) · [ContactPhaseExchange.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactPhaseExchange.lean)

**Assessment** Specific finite obstruction beyond classical parity balance.

[Filmus et al., Lemma 2.12, p. 5](https://arxiv.org/pdf/2212.14685#page=5) balance opposite parities at an inclusion-minimal free pattern when at least two pieces of a partition have a subcube as their union. For the [project’s two-cycle model, Theorem 1, p. 3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/phasecover-note.pdf), the condition is stronger. Which cycle has odd parity must agree across all inclusion-maximal ordinary supports through six hidden bits. The step excluding six uses a search on six to eight active positions. Check the derivation of the 44 finite families and independently regenerate exact covers. Inclusion-maximal need not mean largest cardinality.

**Next test**

Regenerate the six-to-eight-position cover exclusions.

## N07

### Balance across subcube decompositions

**Catalogue claim**

With common pointwise counts, for every support maximal across decompositions the excess of positive over negative fixed-sign products is independent of the decomposition. A missing support forces zero imbalance.

Evidence in snapshot · Lean component + Written argument

[phasecover-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/phasecover-note.pdf) · [ContactPhaseExchange.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactPhaseExchange.lean)

**Assessment** Direct earlier special case and short generalization by a Walsh coefficient.

[Filmus et al., Lemma 2.12](https://arxiv.org/pdf/2212.14685#page=5), attributed there to Kisielewicz, gives equal counts of even and odd fixed parts at a minimal free pattern when at least two pieces of the partition have a subcube as their union. [Kisielewicz and Przesławski, Theorem 12 and §6](https://arxiv.org/pdf/math/0609132#page=7) study additive invariants of box decompositions with their own restrictions on the pieces. In [project Proposition 1 and its consequence, p. 9](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/phasecover-note.pdf), take the Walsh coefficient of the common pointwise count function on support S. Every piece with a free coordinate in S contributes zero. Maximality across all decompositions leaves only exact support S, each contributing its fixed-sign product times 2 to the power −cardinality of S. The imbalance is therefore independent of the decomposition. Check prior box-index definitions for arbitrary multiplicities before assigning priority.

**Next test**

Check box-index work with multiplicities.

## N08

### One saturated progression forces every binary carry

**Catalogue claim**

Take all steps of one nonzero increment on subset scores. Assume no repeated score touches an edge. Isolated scores have unrestricted multiplicity. If the masks have binary rank r and one path has 2ʳ vertices, every step is a binary carry on whole blocks with suitably oriented power-of-two weights.

Evidence in snapshot · Written argument

[monophase-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf)

**Assessment** Strong extension candidate. The endpoint code and variance method both have prior sources.

[Haily and Harzalla, Theorem 4, p. 82](https://file.scirp.org/pdf/IIM_2015032515385872.pdf#page=3) give uniqueness up to equivalence of a binary distinct-Hamming-weight code of dimension r and length 2ʳ−1. That code repeats the independent coordinates in blocks of sizes 1,2,4 and successive powers of two. [Erdős, §6, pp. 10–11 of the scan](https://users.renyi.hu/~p_erdos/1956-17.pdf#page=10) reports the classical Moser second-moment argument for distinct subset sums.

[Project Theorems 5–6, pp. 9–11](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf) start from arbitrary real weights, every edge of one nonzero increment, repeated scores isolated from those edges, and one path filling the entire binary mask span. If every grouped weight is already a positive integer and their sum is 2ʳ−1, repeating coordinates gives the earlier code problem. Deriving that integral block structure and forcing every step in other cosets to be a carry are the candidate advances. Audit the half-integer case in N12 and the argument forbidding an off-path tie next to an edge.

**Next test**

Audit integral reduction and off-path tie exclusion.

## N09

### Antichains and bounds for ordinary split sets

**Catalogue claim**

In the affine-half ring reduction the directed labels satisfy an antichain restriction. The exclusion of two separate singleton markers limits each ordinary split set to at most one quarter of the outside readings, independently of the hidden dimension.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[monophase-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf) · [ContactMarkerGraph.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactMarkerGraph.lean)

**Assessment** Known antichain bound plus specific restrictions on the sign model.

[Sperner’s theorem, Theorem 1.1 in this exposition](https://www.abelromer.com/static/extremal.pdf#page=1), gives at most six incomparable subsets of four arms. [Project Theorems 1–2, pp. 3–6](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf) first have to exclude nested labels by using scores and the required cycle parities. The quarter bound then needs exclusion of separate singleton representations of Y and Z and the restrictions on repeated two-position cells. Check the singleton deletion step and the treatment of ties independently. The antichain cardinality by itself cannot bound the mass of an individual support.

**Next test**

Verify marker deletion and ties on repeated two-position supports.

## N10

### Does an affine half always force a cycle?

**Catalogue claim**

At five and six hidden bits a noncycle above the agreement threshold would have a correct affine half and a fixed odd cycle at all maximal ordinary split sets. Do these necessary restrictions exclude every such system?

Evidence in snapshot · Written argument

[phasecover-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/phasecover-note.pdf) · [monophase-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf)

**Assessment** Open problem. Record the necessary conditions without crediting a classification.

[Project status](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#when-prediction-forces-a-cycle) still allows imperfect agreement above 9/16 at these two dimensions. N05 forces an affine half and N06 forces the same odd cycle at all maximal supports. The [known subcube parity lemma](https://arxiv.org/pdf/2212.14685#page=5) controls balance without the full real solution-table requirement. A decisive test would enumerate the remaining single-phase support families, then enforce all solutions of their common real equations. Finding a partial family that tiles some readings would leave the full question open.

**Next test**

Filter single-phase support families by the full real sign table.

## N11

### A local recognition theorem for binary carries

**Catalogue claim**

With every step of a specified increment drawn and no edge touching a repeated score, a path component fills its own binary span exactly when the changed sets are nested. Every nested stretch on h distinct masks extends to 2ʰ vertices using only those masks.

Evidence in snapshot · Written argument + Finite evidence

[monophase-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf)

**Assessment** Candidate local converse beyond the classical binary count.

In the [distinct-weight code of Haily and Harzalla, Proposition 3 and Theorem 4](https://file.scirp.org/pdf/IIM_2015032515385872.pdf#page=3), successive scores change nested prefixes of the digit blocks. [Project Theorem 7, pp. 11–12](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf) also claims the reverse implication on one component and extension of a contiguous chain of h distinct masks to 2ʰ vertices. It uses every possible fixed-increment step and a unique starting pattern on each changed set. Check that masks outside the local span may coexist without obstructing extension. The conclusion does not constrain those outside masks to carry on the same blocks.

**Next test**

Verify extension in the presence of outside masks.

## N12

### The exceptional progression when only the path scores are unique

**Catalogue claim**

After grouping coordinates on an affine r-space with globally unique scores 0 through 2ʳ − 1, the only departure from ordinary digits replaces three weights including the unit by four half-integers with an even-parity condition. Ties then touch an edge off that space.

Evidence in snapshot · Written argument

[monophase-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf)

**Assessment** Candidate classification beyond positive integral Hamming weights.

[Haily and Harzalla, Theorem 4](https://file.scirp.org/pdf/IIM_2015032515385872.pdf#page=3) gives uniqueness up to equivalence of the binary linear code of dimension r and length 2ʳ − 1 whose codewords all have distinct Hamming weights. [Project Theorem 8, p. 12](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf) permits real affine scores with globally unique values on a full progression, including off-space ties that may touch edges. For L = 1 + 2ᵇ + 2ʲ, the replacement uses weights L/2, L/2−1, L/2−2ᵇ and L/2−2ʲ under one even check. We checked all 20 choices with 3 ≤ r ≤ 6 and 0 < b < j < r. Every integer score occurred once and the odd layer contained a repeated L/2 with both adjacent values. These checks establish examples. The exhaustive classification needs review of the denominator and pairing argument.

**Next test**

Review the exhaustive denominator and pairing argument.

## N13

### Three quarters is the threshold for a single parity check

**Catalogue claim**

Take a progression of globally unique subset scores. If its vertices fill more than three quarters of their binary affine span, grouping positions that change together leaves independent bits or exactly one even-parity check. A bit toggling on every step forces independence. Both conclusions can fail at equality.

Evidence in snapshot · Written argument + Finite evidence

[nonnested-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf)

**Assessment** Strong candidate for a stability theorem about structured paths.

[Cascudo et al., p. 1](https://arxiv.org/pdf/1407.0848) define the square of a linear code by spanning all coordinatewise products. The [project’s Theorem 1, pp. 2–3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf) effectively proves that this square gains at most one dimension over the grouped binary span W under a globally unique score progression longer than three quarters of W. The key is a real-score reflection on an observed affine square. An escaping product forces an odd total score. The paired-point set for any direction has density above one half, so its product map modulo W has rank at most one. The rest uses bilinearity and distinct grouped coordinate forms. Verify the reflection outside W, especially the equality examples, before invoking general small-square code results.

**Next test**

Test the escaping-product argument and both equality examples.

## N14

### A full step component cannot miss just one vertex at rank four or above

**Catalogue claim**

Draw all edges for a fixed nonzero increment, with no repeated score touching any edge. A component of binary rank r ≥ 4 either fills its span or misses at least two vertices. Two missing vertices are attainable. At rank three, seven vertices require grouped weights (3, 5, 6, 7) in half-step units up to the stated symmetries.

Evidence in snapshot · Written argument + Finite evidence

[nonnested-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf) · [monophase-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/monophase-note.pdf)

**Assessment** Specific near-full-path candidate. The usual modular small-defect theorems have different hypotheses.

[Cambie, Gao, Kim and Liu, Theorems 1.4–1.7](https://arxiv.org/pdf/2308.03748#page=2) classify modular distinct sums at selected moduli near 2ʳ. Their offset changes a modulus. In [project Theorem 2, p. 3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf) the defect counts points absent from a fixed-increment component in its own binary span. We enumerated the weights (3,5,6,7)/2. In doubled units the two rank-three paths are 3,5,…,15 and 6,8,…,18, with 0 and 21 isolated. The proposed impossibility of defect one above rank three needs a separate argument for the single parity check left by N13.

**Next test**

Check exclusion of a lone missing vertex when a parity check remains.

## N15

### Small deficits are governed by binary partitions

**Catalogue claim**

In the same component model, let g count the missing vertices out of 2ʳ. If g√r/2ʳ tends to zero with increasing r, eventually the groups are independent, g is even and their oriented weights are 2ʲ(1 + 2bⱼ) in step units. The nonnegative integers bⱼ satisfy Σ 2ʲbⱼ = g/2. Every such list occurs for even g below 2ʳ/4. Lean checks supporting period and counting lemmas.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[nonnested-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf) · [ContactDenseProgression.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactDenseProgression.lean)

**Assessment** Exact prior valuation criterion. Forcing modular completeness from the real path remains the high-value candidate.

[Cambie, Gao, Kim and Liu, *Acta Arithmetica* 217 (2025), 295–307](https://doi.org/10.4064/aa231107-13-9), [Theorem 1.4](https://arxiv.org/pdf/2308.03748#page=2), already prove that distinct subset sums modulo 2ʳ are equivalent to one weight of each 2-adic valuation 0 through r−1. Their [Appendix A](https://arxiv.org/pdf/2308.03748#page=10) also considers perturbations of powers of two. Thus, once modular completeness and positive integral weights with total 2ʳ−1+g are known, writing the weights as 2ʲ(1+2bⱼ) and summing immediately gives Σ2ʲbⱼ = g/2.

[Project Theorems 3–4, pp. 5–12](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf) begin instead with a path missing g vertices and g√r/2ʳ tending to zero. Check how this forces independence, integral weights, the initial score g and distinct residues. We enumerated all 1,827 converse parameter lists for 3 ≤ r ≤ 8 and even g < 2ʳ/4. Each gave distinct sums and a maximal consecutive component of rank r and length 2ʳ−g. This checks the construction separately from the asymptotic implication.

**Next test**

Audit asymptotic independence, modular completeness and initial score g.

## N16

### A sharp one-third bound for five ring differences

**Catalogue claim**

In the two-cycle reduction with an affine half, five of the seven nonzero differences change a cycle parity. With a component above three quarters spanning that difference’s masks, and either both parities changing or only one odd group weight, its contribution is strictly below one third of outside readings. Partial rings approach the bound.

Evidence in snapshot · Written argument + Finite evidence

[nonnested-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf)

**Assessment** Model-specific coverage candidate. A sharper finite weighted inequality follows from the note’s argument.

[Sanders, proof of Lemma 4.12, p. 9](https://arxiv.org/pdf/math/0605520#page=9) uses Riesz products on dissociated characters. A signed-representation sum with a factor z per nonzero term is the corresponding coefficient of a product with factors 1 + z(Xʷ + X⁻ʷ), using formal exponents for real weights. [Project Corollaries 1–2, pp. 13–15](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf) use z = 1/4. They require a component above three quarters spanning all masks of that difference, and either both cycle parities changing or a unique odd group weight. The examples approaching one third allow missing readings.

**Derived check.** Suppose n ≥ 1 real weights have distinct subset sums, d ≠ 0 and 0 < z ≤ 1/2. Sum z raised to the number of used weights over all signed representations of d, with coefficients in {−1,0,1}. Then

**F(d) ≤ z + z² + ⋯ + zⁿ.**

Equality holds exactly when the absolute weights are the n numbers 2ʲ times the absolute value of d for 0 ≤ j < n. This strengthens the finite numerical estimate for the representation sum. It makes no priority claim.

**Proof.** Orient the weights and d positively by changes of sign. Require the starting subset to contain every position with coefficient −1 and no position with coefficient +1. A representation with s used weights therefore allows starting subsets of mass 2⁻ˢ. The successor has sum exactly d greater. Distinct subset sums make the successor unique and the two subsets determine the representation. Hence the sets of possible starts are disjoint. At least the maximum subset sum has no successor. With no singleton representation, s ≥ 2 and hence F(d) ≤ 4z²(1−2⁻ⁿ). This is at most the displayed sum because 4z(1−z) ≤ 1 and 1−2⁻ⁿ ≤ 1−zⁿ. Equality here would require z = 1/2 and a successor for every subset except the maximum. Ordering the distinct scores would then give a single progression starting at zero. Its first positive term d must be the smallest weight, contradicting the absence of a singleton.

With a singleton d, every other representation must use that weight with negative sign. Otherwise their starting sets intersect. Removing it gives exactly the representations of 2d by the remaining weights, so F(d) = z + zF_remaining(2d). Induction from the empty sum of representations proves both the inequality and the equality criterion. At z = 1/4 the sharp finite bound is (1−4⁻ⁿ)/3. We tested the bound and equality condition in 19,915 cases using distinct-sum selections of one to five weights from 1 through 11, every positive represented target and z in {1/10, 1/4, 1/3, 2/5, 1/2}. The next literature search should target sharp coefficients of these weighted Riesz products.

**Next test**

Search sharp Riesz product coefficient inequalities and check the partial-model limit separately.

## N17

### Which progressions fit a partial ring?

**Catalogue claim**

A rational subset list with distinct sums and at least one unit step embeds for either parity-preserving difference in the two-cycle model. For each of the other five differences a common changing position suffices. These constructions allow missing readings.

Evidence in snapshot · Written argument + Finite evidence

[nonnested-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf)

**Assessment** Standard separation device with a specific realization candidate.

[The digit construction for reducing three-dimensional matching to subset sum](https://www.cs.princeton.edu/~wayne/kleinberg-tardos/pearson/08PolynomialTimeReductions-2x2.pdf#page=11) separates independent equality conditions by positions with no carries. [Project Theorem 5, p. 14](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nonnested-note.pdf) separates them instead by rationally independent real parameters within each block. Zero coefficients on those parameters force an entire block to move together. The extra claim is an isolated copy of the given step graph satisfying the required two-cycle parities. The two parity-preserving choices admit arbitrary rational distinct-sum lists with a unit step. The other five require a common changing position. Verify that no extra steps leave the copy and keep the construction explicitly partial.

**Next test**

Check that no additional steps leave the embedded graph.

## N18

### A perfect reading table can miss sign patterns

**Catalogue claim**

In a fully paired noncycle with an affine half, fixing one of four reference arms must reveal both omitted and repeated sign patterns for at least one choice of arm. The energy and counting tests allow ties. Every tied score is midway between untied scores that differ within the tie-mask span.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[joint-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-note.pdf) · [ContactSignEnergy.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSignEnergy.lean)

**Assessment** Elementary energy identity feeding a candidate structural statement about tied subset sums.

The first-order count coefficients are standard Walsh coefficients by [O’Donnell, Proposition 1.8](https://arxiv.org/pdf/2105.10386#page=25). In [project Theorems 4–5, pp. 6–7](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-note.pdf), a nonconstant integer count of mean one forces both omissions and repeats. The stronger midpoint statement uses two signed generating functions marking both a real score and its binary coset modulo the span of tie masks. Opposite parity in each cycle cancels tied terms in each factor. Their product still has a nonzero coefficient at twice the tied score, forcing two distinct untied scores in the same coset. [Glaudo and Kravitz, Theorems 1.5–1.6](https://arxiv.org/pdf/2305.11062#page=2) treat subset-sum reconstruction in groups without elements of order two. The added binary quotient can violate that assumption. Check exactly where paired-model tie multiplicity and parity are used.

**Next test**

Verify exact tie multiplicities and opposite cycle parities.

## N19

### At least seventeen hidden dimensions in a four-difference case

**Catalogue claim**

In the affine-half reduction, take three two-position supports on one cycle and restrict the nonzero differences, up to sign, to Y ± Z and X ± Y in the note’s coordinates. All four must occur. Removing inactive groups leaves real codimension one, binary excess at least 17 and at least 18 active ordinary positions. Attainment is open.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[joint-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-note.pdf) · [ContactExteriorPartition.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactExteriorPartition.lean) · [ContactExteriorIncidence.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactExteriorIncidence.lean)

**Assessment** Conditional lower-bound candidate. No attaining example follows.

The [minimal cycle observation of Linial and Peled, p. 22](https://sites.math.duke.edu/~rtd/readgroup/LinPel.pdf#page=22) illustrates why codimension-one faces need at least two incident facets. Over the binary field, a family of k-sets with zero boundary therefore has at least k+1 members when nonempty. Each of the k deletions of a fixed member needs a different neighbour. This part is elementary. [Project Theorems 9–11, pp. 12–16](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/joint-note.pdf) additionally force the zero-boundary relation from the reading and actual partitions, real codimension one, all four differences, binary excess at least 17 and at least 18 active ordinary positions. These claims require three two-position supports on one cycle and restriction to Y ± Z and X ± Y. Recheck the independent direction count, including the extremal intersection cases, and search for realizations before describing either bound as sharp.

**Next test**

Audit extremal support intersections and seek attainment separately.
