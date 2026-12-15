# Q · Which sign changes are really free?

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

Sources are [*Which signs inside a path can matter?*](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/spectrum-note.pdf), [*Reciprocity in ring signings*](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/singleton-note.pdf), [*A finite bound for the last internal sign*](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/influence-note.pdf) and [*When every internal sign is free*](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/collapse-note.pdf). The first test asks for an all-odd equation modulo eight. A direct realization includes all sign solutions of the real equations and covers precisely the even words once up to reversal. An active interior is a sign inside a merged path that cannot be reversed independently at every solution. The parameter t is the binary excess.

## Q01

### Interior signs bounded independently of length

**Catalogue claim**

For a path forest with t ≥ 2 hidden bits passing the first test, at most 2^(t−1) − 2 internal signs resist independent reversal. The argument pairs Fourier coefficients and excludes the potential equality case of a weaker bound.

Evidence in snapshot · Written argument

[spectrum-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/spectrum-note.pdf)

**Assessment** The permanent input is established. The reduction and the exclusion of equality deserve priority comparison.

[Crespi, Propositions 5–7, pp. 4–6](https://arxiv.org/pdf/1502.06372#page=4) gives the binary suppression criterion with repeated rows, equivalent by transposition to repeated columns. For arbitrary abelian groups of prime-power order, [Wang and Zhang, Theorem 2.1 and proof of Theorem 1.3, pp. 4–5](https://arxiv.org/pdf/2605.05117#page=4) identify the unique partition term of minimum valuation. After labeling repeated columns this yields the valuation of the factorial in the spectrum study's Lemma 1. The note credits both sources.

The application is the product identity (SP). The first test halves the available shifts. Choosing a charge so that the selected labels sum to zero on its kernel makes the top square-free coefficient nonzero if 2^(t−1) active signs exist. This yields the preliminary bound. Theorem 7 rules out even one fewer by analyzing the next coefficient, activation of links and the remaining even-excess case. Compare structured hyperplane covers with coefficients tied to a character table, especially equality at one below the degree.

**Next test**

Compare structured hyperplane covers at one below degree.

## Q02

### One remaining sign and six labels

**Catalogue claim**

At three hidden bits at most one internal sign is active. If one remains, simultaneous path reversals have four to six distinct labels. The bound on labels uses a finite exclusion.

Evidence in snapshot · Written argument + Finite evidence

[spectrum-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/spectrum-note.pdf)

**Assessment** Intermediate structural exclusion subsumed by Q06.

The binary criterion of [Crespi, Propositions 5–7](https://arxiv.org/pdf/1502.06372#page=4) controls cancellation of a permanent. It puts no direct bound on occupied labels in a system with prescribed endpoint scores. At excess three, Theorems 8 and 10–13 of the spectrum study reduce two surviving interior signs to tied magnitudes, constrain their labels, and exclude the pair.

For a single survivor the labels span a three-dimensional affine space, so at least four occur. Theorem 14 uses a finite rectangle exclusion for seven or eight labels. Q04 and Q06 subsequently exclude the remaining cases. Treat this as a lemma in that chain. Review which rectangle partitions are forced by exact sign closure.

**Next test**

Check the rectangle partitions underlying Theorem 14.

## Q03

### Endpoint reciprocity with several lifts

**Catalogue claim**

Under full even coverage and an all-odd form modulo eight, disjoint neutral changes give reciprocal binary responses. Mutual orthogonality and a quadratic linearization give a recognition test. Equal spans alone do not decide it.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[singleton-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/singleton-note.pdf) · [ContactEndpointReciprocity.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactEndpointReciprocity.lean)

**Assessment** Classical quadratic refinement on a quotient, with a substantive use of complete reading coverage.

[Morgan, §3A, Definition 3.1 and following discussion, p. 846](https://msp.org/ant/2019/13-4/ant-v13-n4-p03-p.pdf#page=10) reviews quadratic refinements as an affine space of linear choices. [Haah, Definition III.1 and Lemma III.4](https://arxiv.org/pdf/1709.08658#page=13) gives weighted binary divisibility on linear spaces. An odd-weighted half sum on the even indicators polarizes to the dot product.

Theorem 1 of *Reciprocity* uses full coverage, permitting several lifts, to translate by an observed row so the refinement vanishes on the paired kernel G. Every neutral change can then be represented by a translated row plus an element of G. This forces D = W ∩ G⊥ to be self-dual. On W/W⊥ the remaining test is whether b · g is linear on the observed images. Expanding the vanishing pairing on D gives the reciprocal response formula. The equal-span example on p. 3 illustrates why testing only the span would miss a cubic term. Compare nonlinear subsets of binary symplectic spaces projecting onto every charge.

**Next test**

Compare nonlinear subsets projecting onto every charge.

## Q04

### Four reversal labels force free interiors

**Catalogue claim**

For passing unique path systems with three hidden bits, four distinct reversal labels cannot support the last active interior. This includes the intersection-closed case under the stated hypotheses.

Evidence in snapshot · Lean component + Written argument

[singleton-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/singleton-note.pdf) · [ContactEndpointReciprocity.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactEndpointReciprocity.lean)

**Assessment** Conditional structural step toward Q06.

[Randriambololona, Corollary 2.36](https://arxiv.org/pdf/1312.0022#page=25) explains the familiar disjoint-support structure of a product-closed binary code. Here the reversal space contains the all-ones word. At dimension four, intersection closure therefore gives four labels. Neither that decomposition nor weighted self-orthogonality alone forces an interior sign to be free.

Theorems 3–6 of *Reciprocity* constrain the endpoint scores, force one path in the reference group, and identify two translates of a self-dual endpoint space using the modulo-eight normal. The final score comparison excludes a survivor for four labels. Compare exactly which of these translations would remain valid under multiple lifts. Only Q03 allows that generality here.

**Next test**

Audit which translation steps depend on uniqueness.

## Q05

### A finite bound for five or six labels

**Catalogue claim**

A common orientation constrains the score differences. After removal of free interiors there are at most 15 readings at five labels or 19 at six. The local enumeration counts necessary mask conditions only.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[influence-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/influence-note.pdf) · [ContactCutResponse.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactCutResponse.lean)

**Assessment** Conditional reduction with elementary rank counting and a separate score argument.

The chain starts from the symplectic pairing discussed in [Morgan, §3A](https://msp.org/ant/2019/13-4/ant-v13-n4-p03-p.pdf#page=10). By Q03 the two response maps are transposes. A qualifying rectangle occupies at most a 2⁻ʳ fraction on each side for response rank r. Their product gives 4⁻ʳ in Theorem 1 of the finite-bound study. At a nonzero charge three nonconstant comparisons cannot cover everything. This forces all influence edges to have a common difference.

Theorems 3–9 then exclude such edges, derive a common score orientation, and bound each label by three paths, with only two at the exceptional fifth point. Thus 14 or 18 paths give at most 15 or 19 readings after splicing. The local counts on p. 16 are necessary tests. The subsequent Q06 exclusion handles compatibility. Audit the passage from the common orientation to the alternating cycle on each label.

**Next test**

Check the transition to one alternating cycle per label.

## Q06

### Independent reversal through three hidden bits

**Catalogue claim**

In the direct model passing the first test forces every shared sign to reverse freely through three hidden bits. Removing such interiors preserves the rank difference and parity question at every denominator. It does not prove the first test passes.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[collapse-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/collapse-note.pdf) · [ContactSignSplice.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSignSplice.lean) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#what-happens-inside-a-path)

**Assessment** Leading candidate in this sequence. Its structural assertion depends on written reductions and exact finite exclusions.

[Bareiss, equation (8), p. 3 of the paper](https://www.ams.org/mcom/1968-22-103/S0025-5718-1968-0226829-0/S0025-5718-1968-0226829-0.pdf#page=3) gives the integer-preserving elimination behind the determinant updates. The general tree state-reduction precedent in [Kashyap, Theorem 3.4](https://arxiv.org/pdf/0711.1383#page=9) concerns linear codes on a specified tree. Neither establishes independent flips in this potentially nonlinear table of real sign solutions.

Theorems 1–3 of *When every internal sign is free* complete the elimination of the five- and six-label cases. Once free flips hold, the sign table is a product and the half-difference lattice splits. Deleted coordinates add twice an integer to the sum, explaining preservation at **each** nonzero integer denominator. The nine Lean checks begin with the flip hypothesis. The proof of that hypothesis, including the 92,571-partition search and the final score checks, requires independent audit. The theorem assumes the first test passes and leaves universal parity open.

**Next test**

Independently verify five- and six-label exclusions and determinant pruning.

## Q07

### Sparse odd witnesses at rank difference one

**Catalogue claim**

At three hidden bits and rank gap one, an odd-sum integer point implies one supported on at most half the arms with entries 0 and ±1. A divisibility hypothesis limits the extension to larger gaps.

Evidence in snapshot · Written argument

[collapse-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/collapse-note.pdf)

**Assessment** The design and cyclic-group deductions are established. The iterated choice of sparse representatives is the stronger claim to investigate.

[Alavi, Daneshkhah and Praeger, p. 5 and Example 7.8](https://arxiv.org/pdf/2004.04535#page=5) discuss 2-(16,6,2) biplanes. We independently formed the even and odd six-bit classes modulo complement and connected pairs at distance one or five. Every block has six points and all 120 unordered pairs on either side have two common neighbors. The incidence parameters alone are classical. [Stanley, Theorem 2.3](https://arxiv.org/pdf/1602.00166#page=3) explains why a single binary dimension of order-two torsion gives a cyclic 2-primary part.

Theorems 4–6 and Corollary 1 of the collapse study produce actual ternary vectors by successively halving a sextet class. Four solution signs supply each division. Averaging eight orientations gives support at most n among the 2n arms. A cyclic 2-primary group lets one continue to full order and detect odd parity there. At higher rank a divisible combination need not have a divisible summand. Compare sparse representatives of successive torsion classes in lattices generated by binary codes, retaining this restriction.

**Next test**

Compare sparse representatives of torsion classes in binary code lattices.
