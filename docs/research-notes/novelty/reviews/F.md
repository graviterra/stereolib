# F · How many sign rows certify a class?

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## F01

### Binary codes as kernels with exact lengths

**Catalogue claim**

For a binary code of minimum distance at least three the constructed graph realizes that code as the kernel after imposing equal pair sums. A nonzero word of weight w costs w + 2 rows for even w and w + 3 for odd w. A binary construction need not be a full real sign system.

Evidence in snapshot · Written argument + Finite evidence

[individual-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/individual-note.pdf)

**Assessment** Realization candidate.

[Gowers, Freiman homomorphisms, p. 7](https://arxiv.org/pdf/0811.3103#page=7) and [syndrome decoding](https://authors.library.caltech.edu/records/aw9vs-ann16)

The quotient by equal pair sums is the universal space for Freiman relations of order two. Short representatives have a coding interpretation. Constructing a binary graph with a prescribed kernel and making its exact per-codeword cost w + 2 or w + 3 is a more specific metric realization statement. Theorem 5 assumes at least three distinct nonzero check columns and full row rank.

**Next test**

Check degenerate codes and the two parity corrections. Search minimal presentation metrics for affine dependencies. Full real sign closure needs a separate proof.

## F02

### A product parametrizing all nonzero words

**Missing hypothesis in snapshot.** Every factor is nonempty, as required by the formal statement.

**Catalogue claim**

An additive bijection from a finite product to the nonzero elements of a binary vector space has at most one nonsingleton factor. Lean verifies the finite product theorem.

Evidence in snapshot · Lean component + Written argument

[individual-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/individual-note.pdf) · [ContactPuncturedProduct.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactPuncturedProduct.lean)

**Assessment** Direct prior theorem.

[de Caen, Gregory, Hughes and Kreher, Example 7](https://combinatorialpress.com/ars-articles/volume-029-ars-articles/near-factors-of-finite-groups/) as [restated in Theorem 4.3 of the 2026 paper](https://link.springer.com/article/10.1007/s10801-026-01542-7)

The prior theorem excludes a nontrivial near-factorization of an elementary abelian 2-group. For a bijective additive product with two nonsingleton factors, group one of them against the rest. Each partial sum map must be injective by fixing the complementary coordinates. Their images therefore give exactly the excluded two-set factorization of the complement of zero. This proves the result directly for nonempty factors as required by the Lean theorem. Omitting this condition would allow an empty factor and two nonsingleton factors when the vector space has dimension zero.

**Next test**

Add the attribution to the proof notes. Preserve the independent Lean verification as a formalization contribution.

## F03

### One representative of every translation pair

**Catalogue claim**

If a full real sign table selects one member from each pair under a fixed nonzero translation of its binary span, its reduced core has four product-related signs and one to four majority signs. Its half-difference lattice is saturated.

Evidence in snapshot · Written argument

[individual-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/individual-note.pdf)

**Assessment** Classification candidate.

[Green and Sanders on Boolean spectral structure](https://arxiv.org/abs/math/0605524) and [sections of the cube](https://arxiv.org/abs/1810.02729)

A sparse Walsh spectrum and quadratic functions on two bits are familiar. Here the missing step in those comparisons is that a complete set of real sign solutions, selecting a transversal in its own binary span, must have precisely this form after independent and repeated factors are removed. The integral saturation claim is a further conclusion.

**Next test**

Compare with Boolean functions whose graphs contain every cube vertex of their real span. Check the reduction from full real closure to a rank-two polar form before searching majority identities.

## F04

### Why a shortest eight is excluded under full pairing

**Read with F07.** The later result rules out the remaining ten-row case under full pairing.

**Catalogue claim**

At three hidden bits eight cannot be the minimum for a class in the direct model. Failure of a six-row minimum for some nonzero class would force a shortest ten. A 34-point local section and the 36-point extension have different cover problems.

Evidence in snapshot · Written argument + Finite evidence

[individual-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/individual-note.pdf)

**Assessment** Intermediate exclusion.

[Li et al., vanishing flats](https://arxiv.org/pdf/2006.01941#page=3) and [Freiman relations](https://arxiv.org/pdf/0811.3103#page=7)

Four-point dependencies and their incidence codes are familiar. Ruling out a shortest eight for an individual class in a fully paired real sign table uses compatibility of whole parallel sections. The 34-point local calculation and the 36-point extension need separate hypotheses. Later F07 uses this step and addresses the possible ten.

**Next test**

Check extension of the fixed gauge, section by section. Do not list the interim ten-row possibility as a current open question in the direct three-bit case.

## F05

### Forced additive triples in a corrected slice

**Catalogue claim**

Assume the affine prediction works outside a central subspace of codimension at least two, all nonzero corrections occur there and t ≥ 3. The lifted relations include a triple. Their incidence rank ρ satisfies log₂(t) < 84ρ + 36.

Evidence in snapshot · Lean component + Written argument

[fibers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/fibers-note.pdf) · [ContactIsolatedCharacter.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactIsolatedCharacter.lean)

**Assessment** Conditional structural candidate.

[Filmus et al., Lemma 2.12](https://arxiv.org/pdf/2212.14685#page=5) and [Gowers on additive relations](https://arxiv.org/pdf/0811.3103#page=7)

Parity balance on specified subcube patterns and the linearization of pair relations are older tools. The project constrains the family of correction labels using a real equation outside a central slice. Its forced additive triple and the linear bound on log₂(t) in terms of the incidence rank require that structure. Unrestricted sets of lifts can be sum-free.

**Next test**

Audit the step that forces a subcube for each branch and the constants in the incidence count. Record which slices are actually known to exist.

## F06

### Eliminating correction labels simultaneously

**Catalogue claim**

Under the corrected-slice hypotheses every relevant class has a representative on at most min(2ᵗ − 2, 2ᵗ + 2 − ρ) rows. At t = 3 six suffice even with a more general projection on that slice.

Evidence in snapshot · Written argument + Finite evidence

[fibers-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/fibers-note.pdf)

**Assessment** Conditional bound candidate.

[Irreducible subcube partitions](https://arxiv.org/abs/2212.14685) and [covering radius via syndrome representatives](https://www.mdpi.com/2227-7390/14/3/534)

A basis of relations lets one eliminate independent coordinates. The specific issue is preserving a short row representative as many correction labels are eliminated at once. The seven-colour case imposes a subspace condition on free coordinates and requires compatible representatives. The extension allowing extra signs is conditional on the slice assumptions.

**Next test**

Check the minimum of the two stated bounds for small t and verify that the seven-colour argument preserves all extra-sign constraints. Compare the broader eight-row result in F07’s source.

## F07

### Exactly six at every rank gap under full pairing

**Catalogue claim**

At three hidden bits in the direct model each nonzero class killed by two has minimum length six and admits a representative with entries 0 and ±1. The proof includes finite exclusions of the possible ten-row minima. Existence of a nonzero class is open.

Evidence in snapshot · Written argument + Finite evidence

[rankseven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/rankseven-note.pdf) · [tennext-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/tennext-note.pdf) · [individual-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/individual-note.pdf) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#how-many-rows-certify-one-class)

**Assessment** High-priority conditional theorem.

[Vanishing flats and associated codes](https://arxiv.org/pdf/2006.01941) and [Smith form, Theorems 2.3–2.4](https://arxiv.org/pdf/1602.00166#page=3)

Smith form detects the obstruction and vanishing flats supply short relations. Neither gives a shortest representative for every individual class. Rankseven, Theorem 4, uses the exclusion of eight, the dimension-seven search for ten and the full-rank bound in F08. This upgrades generation to a six-row representative with small entries for every nonzero class killed by two under full pairing at excess three. It remains possible that no nonzero class occurs there.

**Next test**

Rebuild the finite exclusion from an independent specification and check that every replacement preserves the targeted class. Seek a realized nonzero class separately. Hidden arms change the bound.

## F08

### Full reading rank at a shortest representative

**Catalogue claim**

With t ≥ 3 hidden bits a full-reading-rank minimum is at most 2ᵗ + 2 for equal-pair-sum binary lifts. Equality forces an ordered structure with a Hamming kernel. For the full real model the bound becomes 2ᵗ in this rank case.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[rankseven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/rankseven-note.pdf) · [ContactPairSpectrum.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactPairSpectrum.lean)

**Assessment** Rigidity candidate.

[Hypercube coloring and linear codes](https://www.mathe2.uni-bayreuth.de/axel/papers/graham%3Anew_bounds_on_a_hypercube_coloring_problem_and_linear_codes.pdf) and [perfect colorings](https://arxiv.org/abs/2311.05566)

Distinct neighbour colours and Hamming check columns have a classical coding explanation. The extra assertion is forced order of the labels from all allowed changes of a shortest witness. Full reading rank here persists under every minimum-length replacement. This condition is needed for the binary bound 2ᵗ + 2, its equality description and the real exclusion of equality.

**Next test**

Check how the maximum witness forces the order. Compare with nonlinear perfect codes, where local neighbour counts alone do not give a Hamming classification.

## F09

### Spectrum and repeated neighbour colours

**Catalogue claim**

A spectral inequality for a cube with equally many colours and coordinates in dimensions divisible by four constrains antipodal differences by neighbour collisions. The maximal-span argument uses additional counting and injection hypotheses.

Evidence in snapshot · Lean component + Written argument

[rankseven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/rankseven-note.pdf) · [ContactPairSpectrum.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactPairSpectrum.lean)

**Assessment** Elementary estimate with conditional use.

[Fourier eigenbasis, §5](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/cs229r-fall20-lec3.pdf#page=4) and [perfect colorings](https://arxiv.org/abs/2311.05566)

For the antipodal difference of colour indicators only odd Fourier levels survive. The adjacency eigenvalue k − 2s has modulus at least two on these levels when four divides k. The squared deviation of neighbour counts from one is twice the number of equal-colour pairs. These give the inequality directly. The injection and maximal-span assumptions do the remaining work in F08.

**Next test**

Check the normalization on both parity halves of the cube. Credit the estimate as a short spectral consequence and the rigidity result separately.

## F10

### The same ten positions with arbitrarily different quotient sizes

**Catalogue claim**

Two 64-sign systems agree on every pattern on the same ten positions, with binary rank eight. The real ranks are twelve and eight. Joining m blocks gives quotient order 16ⁱ with i cubic blocks and unchanged joint observations. Hidden dimension grows with m.

Evidence in snapshot · Written argument + Finite evidence

[rankseven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/rankseven-note.pdf)

**Assessment** Matched example and amplification.

[Smith normal form](https://arxiv.org/pdf/1602.00166#page=3) and [orbit recovery through moments](https://www.sciencedirect.com/science/article/pii/S1063520323000465)

Equal data on a projection cannot usually determine arbitrary hidden coordinates. This pair fixes the same ten observed positions, their joint patterns and binary rank, while changing the real rank and the integer quotient inside a real sign model. Multiplication of orders is immediate for a direct product. The nontrivial check is identification of the glued lattice and the common observation map.

**Next test**

Verify the two integer indices with independent minors or Hermite form. Check whether the observed data are sets or distributions and keep the growing hidden dimension explicit.

## F11

### One adaptive comparison or three fixed positions

**Catalogue claim**

For the matched 64-sign systems every nonzero pattern can be separated by one extra position chosen afterward. The best pair fixed beforehand covers 14 of 15. Exactly 1,534 triples cover all 15. The unlit row cannot be distinguished.

Evidence in snapshot · Finite evidence

[matched-sign-probes.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/matched-sign-probes.md) · [rankseven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/rankseven-note.pdf)

**Assessment** Finite test-cover result.

[Test Cover](https://arxiv.org/abs/1204.4368)

Make the 15 distinguishable nonzero patterns the universe. Each extra position covers the patterns for which it separates the two systems. A position chosen after seeing a pattern requires only coverage of each element somewhere. Fixed choices must cover the whole universe. The 14-of-15 maximum for pairs, 1,534 successful triples and all-dark failure are facts about this instance.

**Next test**

Rebuild the coverage bitmasks on the pinned positions and count distinct labelled triples. Keep the indistinguishable pattern outside the successful domain.
