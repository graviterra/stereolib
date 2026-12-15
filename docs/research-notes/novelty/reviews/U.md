# U · Residues, empty simplices and short zero sums

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## U01

### One representative per occupied residue class

**Catalogue claim**

Fix a convex set containing integer points. An arbitrary representative from each occupied class modulo m ≥ 2 recovers their real affine span. The representative difference lattice has index coprime to m in the full difference lattice. The associated saturation quotients agree on the primary parts at primes dividing m.

Evidence in snapshot · Lean component + Written argument

[reslift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf) · [ContactResidueDescent.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactResidueDescent.lean)

**Assessment** Elementary consequence of an established technique. Low priority as an independent discovery.

[Korneenko and Metelskii, Theorems 1–2](https://link.springer.com/content/pdf/10.1007/BF02573965.pdf) use congruent lattice points and intermediate points in their convex hull. In [the project’s Theorem 1, p. 2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf), apply that step to every point x and its chosen representative a. Then x−a is m times a difference of feasible integer points. The quotient of the two difference lattices is finitely generated and multiplication by m is onto, so its order is finite and coprime to m. This also gives the assertion about primary components. No boundedness is needed. The source proves a collinearity result. The arbitrary representatives and the index statement are the refinements to look for in lattice-spanning work.

**Next test**

Check arbitrary representative statements in lattice-spanning literature.

## U02

### Every real dimension and binary primary quotient at fixed residues

**Catalogue claim**

Now vary the convex set but fix q distinct binary residues of affine rank r in n coordinates. The possible real dimensions d run from r to min(n, q − 1). The 2-primary quotient has exactly d − r nontrivial factors, of arbitrary power-of-two orders. The construction uses exactly q integer points.

Evidence in snapshot · Written argument + Finite evidence

[reslift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf)

**Assessment** Extension of a known construction, with a precise additional requirement.

[Abend and Schymura, Proposition 4.4, pp. 13–14](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=14) already use distinct binary columns over a diagonal block pI. At p = 2 this gives the simplex case with elementary binary quotient. [Project Theorem 2, pp. 2–3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf) preserves any prescribed labelled subset, allows surplus points, and uses a different even height for each added dimension. Its sufficiency check is short. An integral projection onto the binary cube is a corner, so it can use only one lifted point. Smith form forces exactly d−r even entries for binary affine rank r and real dimension d. The prescribed residue and mixed-height statement merits a targeted check against earlier lifting constructions.

**Next test**

Search Reeve-type liftings for simultaneous arbitrary prescribed residues and Smith factors.

## U03

### The logarithmic deficit for empty lattice simplices

**Catalogue claim**

The deficit of the maximum cyclicity rank from dimension d equals the smallest affine rank of d + 1 points over some prime field with only constant zero sums of prime length, repetitions allowed. This puts the deficit between ⌈log₄(d + 1)⌉ and ⌈log₂(d + 1)⌉. The note addresses Abend and Schymura’s Question 5.2 using Zakharov’s bound.

Evidence in snapshot · Written argument

[reslift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf)

**Assessment** Strong candidate for an answer to a published question. The proof of the asymptotic statement is independent of the computer searches.

[Abend and Schymura, Question 5.2 and Remark 5.4, pp. 15–16](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=16) explicitly ask whether the deficit is logarithmic and flag a zero-sum connection in dimension eight. Their Proposition 5.1 gives a bound depending on the prime. [Naslund, Theorem 2 and (1.1), p. 3](https://arxiv.org/pdf/1701.04942#page=3) already bounds the relevant set size by less than 4ʳ for odd primes. That set theorem is unconditional. [Zakharov, Proposition 1.3, p. 3](https://arxiv.org/pdf/2002.09892#page=3) gives a sharper prime-uniform bound. The sequence theorem and its large-prime assumption are unnecessary.

Here is a direct check of [Theorem 3, pp. 3–4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf). Choose a prime dividing every nonunit Smith factor of the edge matrix. Its rank r modulo that prime equals the dimension d minus the number of such factors. A nonconstant sum of p vertices that vanishes modulo p would give an integral average distinct from every vertex. Thus d+1 ≤ 4ʳ. Conversely the binary construction in Abend and Schymura’s Theorem 4.5 gives r ≤ ⌈log₂(d+1)⌉ at the optimal rank. For the exact inverse formula at any fixed prime, choose the smallest r with a large enough set, normalize a field affine basis, and give every remaining point its own height p in a fresh coordinate. An integral point has barycentric coefficients in multiples of 1/p, so the same average test proves emptiness. This also checks the converse.

The candidate contribution is the exact inverse relation and answer to Question 5.2. A forward search of [the published article’s OpenAlex record](https://openalex.org/W4412450141) returned one indexed citation, [a study of graphical Hermite matrices](https://arxiv.org/abs/2511.03822), on a different problem. Index coverage is incomplete. Check the authors’ thesis, later preprints and the terminology of terminal quotient singularities before asserting priority.

**Next test**

Check forward citations, thesis and terminal quotient literature for an earlier bridge.

## U04

### Twenty dimensions with exact maximum cyclicity rank

**Catalogue claim**

The maximum number of generators for the quotient of an empty d-simplex is d − 4 for d from 10 through 19 and d − 5 for d from 35 through 44. The proof combines a polynomial estimate with finite cap data. The separate ten-site argument handles d = 9.

Evidence in snapshot · Written argument + Finite evidence

[reslift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf) · [sixth-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf)

**Assessment** Candidate numerical consequences of U03. A major ingredient has prior circulation.

[Wu and Peng, Theorem 1.1(1), p. 2 and proof, p. 4, December 11 preprint](https://zenodo.org/records/25068162/files/egz_all_dimensions.pdf) give the two-argument contraction bound for dimension at least four. Their later argument also notes the dimension-three bound 10. The same calculation in [the project’s Lemma 1 and Theorem 4, pp. 4–6](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf) gives 10 and 35 as the cutoffs. [Edel, Ferret, Landjev and Storme, introduction and Theorem 1.2, pp. 1–2](https://www.yvesedel.de/Papers/EFLS.pdf) document the classical 20- and 45-point ternary caps. We independently checked all 1,140 and 14,190 distinct triples of the displayed sets. Neither set contained a zero-sum triple. Via U03 the intervals 10–19 and 35–44 follow. Check earlier prime-specific tables for these intervals, and credit the contraction and cap constructions separately.

**Next test**

Look for earlier exact rank tables. Credit the two-argument contraction separately.

## U05

### Realizing arbitrary exponents together

**Catalogue claim**

The group theorem gives necessary and sufficient prime-rank bounds for empty simplices in dimensions 1–8, 10–19 and 35–41. Arbitrary exponents are allowed and the bounds are attained simultaneously. In dimension eight the limits are four for the 2-rank and five at every odd prime.

Evidence in snapshot · Written argument + Finite evidence

[nine-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nine-note.pdf)

**Assessment** Candidate extension concentrated in dimensions 8, 16–19 and 35–41.

In dimensions 1–7 and 10–15 the construction uses simple changes of diagonal entries in [Abend and Schymura, Proposition 4.4](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=14). When the allowed odd rank exceeds the binary rank by one, this alone does not suffice. The 20- and 42-site constructions come from [Edel et al., Theorem 1.1](https://www.yvesedel.de/Papers/EEGKR.pdf) and [Edel, Theorem 16 and Lemmas 18–19](https://www.yvesedel.de/Papers/prodfNs.pdf). [Project Theorem 7, pp. 17–20](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nine-note.pdf) supplies an extra binary coordinate and a unimodular frame for simultaneous realization with arbitrary exponents. We rebuilt the dimension-eight example. The Smith entries were 1, 1, 1, 3, 6, 6, 6, 6 and all 3,003 multisets of six vertices gave only the nine constant integral averages. Check mixed-order realizations in toric quotient classifications, especially when both prime ranks attain their bounds.

**Next test**

Check mixed-order toric quotient realizations at dimensions 8, 16–19 and 35–41.

## U06

### The prismatic nines

**Catalogue claim**

For every odd prime through 419, nine sites of affine rank three with only constant zero sums of prime length are exactly the prismatic nines of the note. A four-four-one slice criterion characterizes the prismatic case at every odd prime among qualifying nines. Classifying all extremal nines beyond 419 is separate.

Evidence in snapshot · Written argument + Finite evidence

[nine-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nine-note.pdf)

**Assessment** Known configuration with a candidate finite classification and an all-prime recognition criterion.

[Peng and Wu, version 5, Lemma 2.3 and Proposition 4.1](https://zenodo.org/api/records/25113585/files/egz_zp3_exact.pdf/content) define the same family. Their unrestricted sumset result already implies that adding any new point destroys the property at odd primes. Their classification of integral configurations assumes an ambient hollow hull. The finite-field problem has different hypotheses. [Project Theorems 2 and 5](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nine-note.pdf) give the four-four-one slice criterion among qualifying nines and classify all nines passing the six-site test at the 80 odd primes through 419. The numerical cutoff comes from the four-simplex classification. A separate all-prime classification of nines would require an additional proof. Audit the normalized search for omissions, particularly the unique-cover branch.

**Next test**

Audit the unique-cover pruning and refrain from extrapolating beyond the finite prime range.

## U07

### Ten sites give a sharp support bound at every modulus

**Catalogue claim**

For ten labels in (ℤ/n)³ with n ≥ 2, seek a zero sum of n entries, with repetitions and at least two distinct labels. The worst-case minimum support is two at even n, three at odd multiples of three, six at 19 and 31, and five elsewhere. The proof uses exhaustive finite checks, symbolic reductions and an external classification.

Evidence in snapshot · Written argument + Finite evidence

[sixth-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf) · [nine-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nine-note.pdf)

**Assessment** High-priority candidate. The exceptional support thresholds are more specific than the usual zero-sum constants.

[Iglesias-Valiño and Santos, Theorems 1.6 and 1.9, pp. 3–6](https://arxiv.org/pdf/1908.08933#page=3) classify individual empty four-simplices. Above prime volume 419 the alternatives used in [project Theorem 1, §§1–10](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf) match their list. The project requires all five-element subsets of ten labels to fit a common dependence space. [Han and Zhang, Theorem 1.1, version 2](https://arxiv.org/pdf/2611.25050v2#page=1) constrain sequence length for sufficiently large odd moduli. That alone supplies no five- versus six-label distinction.

We independently row-reduced the displayed examples over the two prime fields. All 252 five-subsets in each example avoided a violation. Across the 210 six-subsets there were 172 six-label multiplicity vectors at 19 and 544 at 31. On indices 0, 1, 2, 3, 6, 8 one witness is (2,7,4,3,2,1) at 19 and (4,14,3,6,1,3) at 31. This verifies the exceptional lower bounds. The universal upper bound still depends on the finite search, symbolic exclusions and composite-modulus argument. Independently audit the exceptional prime squares and their product before claiming completion of that audit.

**Next test**

Audit the universal upper bound, especially large-prime elimination and exceptional composite lifts.

## U08

### The group classification in dimension nine

**Catalogue claim**

An empty lattice 9-simplex admits exactly the finite abelian groups requiring at most five generators. The same group classification follows from emptiness of all five-dimensional faces alone. The ten-site proof uses the finite classification through 419 and symbolic arguments for larger primes.

Evidence in snapshot · Written argument + Finite evidence

[sixth-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf) · [nine-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nine-note.pdf) · [reslift-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/reslift-note.pdf)

**Assessment** Strong candidate for a direct answer to a published uncertainty, conditional on the computer-assisted exclusion in U07.

[Abend and Schymura, Remark 5.4 and Proposition 5.5, pp. 16–17](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=17) leave the maximum at five or six because primes above three remain. [Project Corollary 2, p. 18](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf) gives five and describes all finite abelian quotients with at most five generators. A prime rank of six leaves at most three dimensions for residue labels. A violation on six labels gives an additional lattice point on at most a five-dimensional face. For sufficiency ten distinct binary words of length four forbid nonconstant averages at any modulus. This proves a statement about which groups occur under either assumption. It does not assert that empty five-faces imply an empty simplex. Prioritize independent review of the ten-label upper bound, which is the demanding step.

**Next test**

Independently certify the ten-site six-support exclusion and trace subsequent citations.

## U09

### An exact zero-sum test for prescribed empty faces

**Catalogue claim**

In dimension d, take invariant factors qᵢ dividing a common n. A quotient with those factors occurs with specified faces empty exactly when d + 1 labels in the product of cyclic groups of orders n/qᵢ avoid nonconstant length-n zero sums on those faces. The labels need not generate the product.

Evidence in snapshot · Written argument

[sixth-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf)

**Assessment** Mostly a reformulation of an established correspondence with a useful extra sufficiency argument.

[Batyrev and Hofscheier, Remark 2.2 and Theorem 2.3, p. 7](https://arxiv.org/pdf/1309.5312#page=7) describe ordered lattice simplices by finite barycentric subgroups. [Kurylenko, Definition 2.3 and Theorem 2.4, pp. 7–8](https://arxiv.org/pdf/2404.03975#page=7) gives the finite cyclic code version. Reading off height-one words with prescribed supports is immediate there. [Project Theorem 7, pp. 17–18](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf) instead labels the vertices in the quotient of the coordinate grid. If differences fail to generate, the kernel contains a subgroup of the required invariant factors by Smith form. Passing to that subgroup preserves forbidden-support avoidance. Exact recovery of all supports for the original labels is guaranteed in the generating case. Search for the non-generating variant under parity-check matrices over finite rings.

Additional reference · [Kurylenko, Theorem 2.4](https://arxiv.org/pdf/2404.03975#page=8)

**Next test**

Search finite-ring parity-check criteria with prescribed minimal supports.

## U10

### Which exceptional odd ranks can coexist with binary rank?

**Catalogue claim**

For lattice 9-simplices with all four-dimensional faces empty, fixing odd prime rank six allows 2-rank at most five at 19 and four at 31. Both maxima are attained. Testing 43 binary and 28 exceptional odd configurations gives 1,204 pairs. A weight enumerator alone can miss the distinction.

Evidence in snapshot · Written argument + Finite evidence

[sixth-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf)

**Assessment** Candidate mixed-prime classification. Equal weight enumerators alone are a weak basis for novelty.

[Kurylenko, §2.2](https://arxiv.org/pdf/2404.03975#page=7) sets out support size and code equivalence for lattice simplices. [Project Theorems 8–9 and Corollary 4, pp. 19–23](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf) ask a sharper question. With four-dimensional faces empty and odd rank six, the maximum binary rank depends on the exceptional prime. My direct kernel calculation found 62 compatible four-subsets on the displayed representative at 19 and 24 at 31. The two assigned binary witnesses passed. For the two rank-six binary label examples we recovered the same weight enumerator 1+3z⁴+3z⁶+z¹⁰. At 31 the specified permutation for A worked. No triple of compatible four-subsets there had a common index and covered all ten, as B requires. The full classification still uses the 43 by 28 orbit analysis. Check that reduction independently, including uniqueness at 31.

**Next test**

Reproduce all 1,204 orbit pairs independently, including the single odd class at 31.

## U11

### How large can a set with only constant zero sums be?

**Catalogue claim**

For length-n sums in (ℤ/n)³, allowing repetitions, the largest set with no nonconstant zero sum has size eight at every even n ≥ 2 and nine at every odd n ≥ 3. This weak zero-sum statement concerns sets with unrestricted repetition in the test.

Evidence in snapshot · Written argument + Finite evidence

[sixth-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf) · [nine-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/nine-note.pdf)

**Assessment** Substantial prior overlap. The outstanding contribution to test is the uniform upper bound across all odd primes.

Eight for even modulus follows from reduction modulo two and the binary cube. For odd modulus, the nine-point lower bound appears in [Edel et al., Lemma 3.4, crediting Elsholtz](https://www.yvesedel.de/Papers/EEGKR.pdf). A set of ten would yield a sequence of length 10(n−1) without an n-term zero sum by repeating each point n−1 times. Thus [Han and Zhang, version 2, Theorem 1.1](https://arxiv.org/pdf/2611.25050v2#page=1) imply the upper bound for sufficiently large odd integers. [Peng and Wu, version 5, Theorem 1 and Corollary 2](https://zenodo.org/api/records/25113585/files/egz_zp3_exact.pdf/content) imply it for moduli whose prime factors belong to 3, 5, 7, 11 or the primes at least 2¹³¹. These are preprints.

[Project Corollary 1, p. 17](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/sixth-note.pdf) follows once every odd prime is covered, since a violating list modulo a prime divisor lifts by multiplying every count by the complementary factor. This transfer concerns unrestricted repetitions. It leaves the general sequence problem with prescribed multiplicities separate. Recheck both recent preprints and their successors for intermediate prime coverage before making a historical claim.

**Next test**

Check updates to both December preprints. Keep unrestricted repeated labels distinct from bounded-multiplicity sequences.
