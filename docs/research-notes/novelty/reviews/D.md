# D · Four-point sums in binary algebra

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## D01

### A sharp lower bound on the range

**Catalogue claim**

For k effective output bits, no nonzero combination affine, the outputs on four inputs of XOR zero have at least N = 1+k(k+1)/2 distinct sums. Equality is attainable for m ≥ k+1 input bits.

Evidence in snapshot · Lean component + Written argument

[limit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/limit-note.pdf) · [ContactDillon.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactDillon.lean)

**Assessment** High-priority candidate.

[Abbondati, Calderini and Villa, Propositions 1–3, p. 5](https://arxiv.org/pdf/2302.13922#page=5) and [Li et al., §II](https://arxiv.org/pdf/2006.01941#page=3)

Dillon’s condition asks when all values occur. Positive nonlinearity is necessary, and special APN maps achieve all values. A vanishing flat records one value, zero. The project’s Theorem 1 instead minimizes the support including zero while varying both directions and the base point. For k output bits independent modulo affine functions, it asserts at least 1+k+binom(k,2) values. The natural next comparison is the image of the minimum-weight words of an extended binary Hamming code under a rank-k linear map. See the separate reduction in the brief.

**Next test**

Search syndrome counts on Steiner quadruple systems, including projections of all minimum-weight words. Check the induction and exterior-square compensation independently.

[Coding formulation and counterexample](../brief.md)

## D02

### The price of one or two fewer inputs

**Catalogue claim**

For k ≥ 5 the exact minima at m=k and m=k−1 are N+1 and N+5. Five effective outputs give 16, 17 and 21 across the three regimes.

Evidence in snapshot · Written argument + Finite evidence

[limit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/limit-note.pdf)

**Assessment** High-priority candidate.

[Taranchuk and Timmons, §1](https://arxiv.org/pdf/1808.09846#page=1) and [Abbondati et al., §3](https://arxiv.org/pdf/2302.13922)

Earlier rainbow Sidon problems count solutions on intervals. The project counts distinct four-color sets of affine binary planes, then uses these in an extremum over vectorial functions. Its Theorems 4–5 give increments 1 and 5 at m=k and m=k−1 for k≥5. We checked explicit examples with k=5 giving 16, 17 and 21 at m=6, 5 and 4. They demonstrate attainment only. The small-rank exclusions and the step from all maps to a derivative coloring are critical.

**Next test**

Search rainbow circuits in binary affine geometries by color set rather than occurrence count. Re-audit k=5 and k=6 separately.

## D03

### The missing eighth value

**Catalogue claim**

Three effective outputs miss at most one four-point sum. Missing one forces a specific pattern on a four-dimensional input slice after the allowed changes. Four lifted solutions also give a lattice halving test.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[unique-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unique-note.pdf) · [ContactFourPoint.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactFourPoint.lean)

**Assessment** Candidate normal form.

[Li et al., §II on vanishing flats](https://arxiv.org/pdf/2006.01941#page=3) and [the project’s Theorem 1 and Corollary 1, §§5–6](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unique-note.pdf)

At k=3 the number seven follows from D01. The less immediate claim is rigidity. Quotient by a missing value v and write F=(f,g), with g along v. Then g preserves every four-point relation on the graph of f, yet admits no affine extension. The project forces a four-dimensional restriction with four exceptional values on a plane. I reproduced the example by taking values 1,2,4,4 there and zero elsewhere. Exactly 7 in integer notation, the bit string 111, is absent.

**Next test**

Compare Freiman extension results for binary graphs of density one quarter. The independent example does not establish necessity.

## D04

### Algebra of dependencies between plane equations

**Catalogue claim**

The dual defect is a quotient of the cube of an augmentation ideal. The note characterizes its trilinear forms, relates the product to a common radical and detects defects using linear and quadratic components.

Evidence in snapshot · Lean component + Written argument

[algebra-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/algebra-note.pdf) · [ContactWedge.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactWedge.lean)

**Assessment** Partial overlap.

[Berman–Charpin theorem, restated as Theorem 3.6 by Andriatahiny](https://arxiv.org/pdf/1601.07633) and [the project’s §2, equation DA1](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/algebra-note.pdf#page=4)

The augmentation filtration and its identification with Reed–Muller codes are established. In characteristic two, choosing a basis gives a square-zero variable for each generator. The specific point is that the dependencies from a derivative split give the dual of I³/(I² ker β + I ker γ), where β is the derivative-label map and γ the quotient-plane map. The mixed ideal and the converse realization of simultaneous contractions are extra assertions.

**Next test**

Check for an equivalent balanced tensor product or apolarity statement with these two kernels, including the realizability direction.

## D05

### First possible defects and products

**Catalogue claim**

A nonzero defect needs at least 4 inputs, 6 effective outputs and 14 extra sums above N. A nonzero product first needs 5, 20 and 889 respectively. The last two optima need different examples.

Evidence in snapshot · Written argument + Finite evidence

[algebra-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/algebra-note.pdf)

**Assessment** Candidate thresholds.

[Berman–Charpin, Theorem 3.6 in this exposition](https://arxiv.org/pdf/1601.07633) and [the project’s §§3–4 and §22](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/algebra-note.pdf)

Classical squarefree monomial counts explain part of the numerics. On five inputs the 26 non-affine squarefree coordinates distinguish all 1,240 affine planes. Their distinct sums plus zero give 1,241 values, hence 889 above 352. The substantive lower bound must force enough detectable planes for every relevant map, even after restriction. The 20-output minimum and 889 surplus minimum use different examples.

**Next test**

Check the restriction inequality DA6 under a change in effective rank and the small-rank argument for surplus 14. Avoid claiming one simultaneous optimizer.

## D06

### Four balanced reports can force unanimity

**Catalogue claim**

On one eight-site drawing, four distinct reports of even column parity produce 32 hidden patterns. Requiring two E and two Z in every column leaves 31. The omitted case forces agreement at site 1 in all 216 quartets.

Evidence in snapshot · Finite evidence

[quartets-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/quartets-note.pdf) · [direct-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/direct-note.pdf)

**Assessment** Checked instance.

[Li et al., §II](https://arxiv.org/pdf/2006.01941#page=3) and [the eight-site experiment](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/quartets-note.pdf)

Four distinct cancelling words in a binary affine space form a plane. Its eight coordinates can be constant or balanced. Here a report can have several sign lifts, unlike a single vectorial function. I reconstructed the allowed first-arm patterns from the coefficients, then checked every cancelling quartet. All 32 outcomes occur. Exactly 31 survive the requirement that every coordinate be balanced. Each of the 216 quartets allowing the missing mask has a constant first coordinate.

**Next test**

Keep this as a reproducible illustration. A separate general theorem would classify forced coordinates for multivalued lifts.
