# J · What survives a join?

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

The primary project sources are [*When every proper piece preserves parity*](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf), [*Two bits across a ring cut*](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/two-bit-note.pdf), the [six-row study](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf), the [mixed-product study](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf) and the [seven-site study](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf). A direct system here observes every arm in a pair. It has all even readings, with one solution per reading up to global sign reversal, and no odd readings. Excess is the binary dimension of differences including reversal minus the site count. A rank gap compares real span dimension with that binary dimension.

## J01

### One distinguished element decides parity

**Catalogue claim**

On a finite tree with antipodal, even-width tables of constant product exhibiting both readings at each shared pair, suppose every vertex passes. Sum the vertex equation lattices on the shared coordinates to obtain K. Half the sum of the restrictions of any local all-odd equations defines a class θ in the torsion of the quotient by K. It vanishes exactly when parity survives. Otherwise the least depth is one plus the number of times θ can be divided by two in this group.

Evidence in snapshot · Written argument + Finite evidence

[join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#when-every-piece-passes)

**Assessment** The abstract obstruction is exactly a classical Bockstein. The important comparison concerns the identification with actual lifts of the sign tables.

Form a two-term cochain complex. In degree zero take the direct sum of primitive local equation lattices. In degree one take W = ℤ^(2E). The differential δ adds the restrictions to each shared pair. This is the form of a cellular sheaf coboundary, with one incidence sign absorbed into a restriction map. See [Hansen and Ghrist, §2.2, p. 7](https://arxiv.org/pdf/1808.01513#page=7) for the construction over vector spaces. Using free abelian groups retains torsion.

Choose a tuple a of local all-odd equations. Its reduction modulo two is canonical by primitivity, and is a cocycle since each shared arm occurs twice. The connecting map for multiplication by two sends it **exactly** to [δa/2] in the cokernel. This is the integral Bockstein of [Hatcher, §3.E](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312). Its vanishing says the cocycle lifts integrally. [Dutta and Prasad, Theorems 4.1 and 5.4](https://arxiv.org/pdf/1005.5222#page=8) classify automorphism orbits in finite abelian groups. For a nonzero element killed by two, the shortest cyclic 2-power factor carrying a nonzero component determines its orbit. If that shortest factor has order 2ʳ, then r is one plus the element’s height.

Theorems 2–3 of the join note show why the tree of sign tables realizes this abstract complex. The matched sign rows span the full matching space. Integral unit lifts let one correct errors along the tree. The quotient of joined integer points by integrally liftable points is the character group of the torsion, and evaluating this Bockstein gives half the exterior sum modulo one. A minimal-order detecting character can therefore be implemented as an actual lift. These identifications deserve separate review in integral sheaf theory and code realizations. Cyclic matching diagrams need a new surjectivity argument.

**Next test**

Compare integral sheaf obstructions with actual sign-table realizations.

## J02

### The same 512 words and group, opposite parity

**Catalogue claim**

Two ten-pair readouts with hidden arms give the same 512 words up to reversal, with real rank 62, binary rank 61 and a cyclic quotient of order 16. In the group of equation restrictions θ is 0 or 8. One observed pair changes signs without changing its reading. A parity failure adds no sign solution.

Evidence in snapshot · Finite evidence

[join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#when-every-piece-passes)

**Assessment** Explicit instance of J03. The abstract group distinction is immediate.

In ℤ/16ℤ the elements killed by two are 0 and 8. The latter has height three. A character sends 8 to a nonzero value precisely when its value on 1 has denominator sixteen. [Stanley, Theorems 2.3–2.4, p. 3](https://arxiv.org/pdf/1602.00166#page=3) explain the group and rank consequences of a single even Smith factor. Neither rank nor the unmarked group records which element occurs.

Section 8 of the join note describes 1,024 oriented signs, hence 512 readings. The point of the example is a change to a single observed pair preserving all readings, with exact sign closure, rank 62 over the reals and 61 over the binary field. In general the restriction quotient and the half-difference quotient are distinct. Here the local indices are one, so the latter is dual to the former. Compare examples with the same observed columns and a different parity character. Count J02 as evidence for J03.

**Next test**

Check whether keeping the observed columns themselves fixed permits the same change.

## J03

### Failure can require the entire tree

**Catalogue claim**

For any finite tree with an edge and any positive depth h, one can keep all proper connected subtrees passing while the whole tree first fails at denominator 2ʰ. Exposed markers count as exterior. A bit at each vertex changes one pair without changing a reading. The sum of these bits modulo two is the parity on a generator. The model has hidden arms.

Evidence in snapshot · Written argument + Finite evidence

[join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf)

**Assessment** Strong candidate for a constrained realization theorem. The group and parity mechanisms have close antecedents.

[Newman, §3](https://arxiv.org/pdf/1707.09271#page=5) builds efficient abelian presentations using repeated doubling. [Raz and Tzameret, Definition 6.5, p. 207](https://arxiv.org/pdf/0708.1529#page=14) present a modular Tseitin principle in which vertex charges must agree globally after edge cancellation. The latter uses a different graph class and obstruction. On an ordinary tree, local additive balances with a free boundary edge can also be solved by outward correction.

Theorem 4 and Corollary 1 impose all of the following at once. A common residue propagates along the edges. A cut exposes an integral coordinate, forcing that residue to vanish. Changing one observed pair chooses whether a generator has odd sum, while unique coverage, no repeated columns up to sign and full sign closure persist. The construction realizes arbitrary positive depth on any finite tree with an edge. It needs hidden arms. Check for earlier constructions realizing prescribed charge behavior by exact real cube sections on arbitrary trees.

**Next test**

Check for modular charge gadgets realized by full real cube sections.

## J04

### Slope precision on one edge

**Catalogue claim**

For two locally passing sides, compatibility is intersection of their allowed slope sets. If they miss, the power of two dividing the slope difference gives the exact two-adic denominator exponent of both shared coordinates for every rational lift of every odd point.

Evidence in snapshot · Written argument + Finite evidence

[join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf)

**Assessment** Direct local arithmetic once the marker modules and their realizability are established.

[Stanley, Theorem 2.4](https://arxiv.org/pdf/1602.00166#page=3) gives the minor-ideal description. Over the rationals with odd denominator the first marker coefficient of an odd equation is a unit. Eliminating it leaves a single ideal generated by 2ᵏ. All odd choices give slopes in the coset ρ + 2^(k+1)ℤ₍₂₎. Intersecting two such cosets gives the join criterion.

In Theorem 1 of the join note the two normalized marker evaluations have different parities at **every** odd exterior. Their difference (ρ₁ − ρ₂)z₁ is a unit. Hence both marker valuations equal −ν₂(ρ₁ − ρ₂), since the slopes are units and the individual evaluations integral at two. The extra point to check is existence of a lift with no other prime in its denominators. The constructive modular lifting argument supplies that step. Check higher-dimensional marker spaces where individual coordinate valuations can vary.

**Next test**

Compare higher-dimensional markers and the dependence of valuations on lift choice.

## J05

### A forced zero on two marked arms

**Catalogue claim**

In a fully observed unique realization at binary excess three, if the binary span of differences contains reversal of both marked arms alone, the real span contains a vector zero there and equal to ±1 on every other arm. Two such sides cannot form a genuine parity cut.

Evidence in snapshot · Written argument

[join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf) · [algebra-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/algebra-note.pdf)

**Assessment** Candidate structural theorem specific to full observation and excess three.

The four-row argument makes the deleted sign a Freiman homomorphism on the remaining graph. This terminology and the pair-preservation identity are classical, as in [Gowers, p. 7 after Theorem 2.1](https://arxiv.org/pdf/0811.3103#page=7). The fact that a function satisfies that identity alone does not force global affine extension.

Theorem 5 of the join note needs the exceptional four-dimensional graph from the companion work, real sign closure and unique coverage. Its conclusion is a simultaneous zero at the marker with **signs on every exterior coordinate**. A vector supported only on the marker would be a different conclusion. Review the maximal family of balanced quartets and the final exclusion on pp. 11–14 against constrained Freiman extension results.

**Next test**

Audit the maximal family of balanced quartets and the final exclusion.

## J06

### When a join cannot create a rank gap

**Catalogue claim**

For a fully observed genuine parity cut with parent excess at most four, if both children have equal real and binary ranks, so does the parent. At excess four a reduced split with at least two sites on each side has child excesses two and two. All-odd equations on disjoint blocks give a separate closure criterion at any excess.

Evidence in snapshot · Written argument

[join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf) · [two-bit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/two-bit-note.pdf)

**Assessment** Deduction from J05 and the earlier small-excess classification. The dimension accounting is elementary.

Two matching coordinates cost two dimensions over either field. Forgetting them then removes the dimension of the common marker-supported subspace. This is the same state-space accounting underlying [Kashyap, Theorem 3.4 and Corollary 3.5](https://arxiv.org/pdf/0711.1383#page=9), there for linear codes on a specified tree. Here the binary and real spans arise from the same sign table and can have different kernels.

Equation (JR) and Corollary 3 of the join note show that a positive correction needs a marker reversal on both sides. A nonneutral child then has excess at least four, the other at least two, giving parent excess at least five after subtraction. Through four, two gap-free children remain gap-free. The disjoint-block condition in Corollary 2 instead works at arbitrary excess by elimination with odd units. Check the boundary case of child excesses two and four.

**Next test**

Test the child excesses two and four.

## J07

### Thirteen sites for a nontrivial reduced split

**Catalogue claim**

After suppressing freely reversible shared pairs in the fully observed model, a parity cut with at least two sites on each side needs at least thirteen sites. The bound uses the seven-site classification. The bound of sixteen requires a seven-site noncycle and a partner of excess four with the marked reversal in its binary span. Attainment at thirteen is open.

Evidence in snapshot · Written argument + Finite evidence

[join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf) · [seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Specific finite consequence with a stronger conditional bound. Sharpness at thirteen is open.

[Kleitman's diameter theorem and Frankl's equality characterization, as recorded by Wu et al., Theorems 1.7–1.8](https://arxiv.org/pdf/2411.08325#page=3) explain the bound of ℓ + 1 on diameter-two sets used in the conditional sixteen-site argument. Those results impose no sign equations.

The basic thirteen-site bound uses the through-seven census. Each child needs at least six exterior sites. For the two seven-site noncycles we independently evaluated all 4,096 assignments of the remaining twelve arms at each of fourteen marks. All nine levels with multipliers 0, ±2 occurred and were distinct from all four legal marked levels. In particular zero occurs on both sides, preventing a join of two such children. Theorem 6 needs the extra excess-four and reversal hypotheses for the sixteen-site conclusion. Audit the census separately and seek a permitted six-plus-seven split.

**Next test**

Audit the small census and test a six-plus-seven split.

## J08

### Can a genuine cut have nonzero θ under full coverage?

**Catalogue claim**

Every arm must belong to an observed pair. A common homogeneous real system must give every even word exactly once up to reversal and no odd word. Can a genuine cut with locally passing children lose integer parity? Irreducible systems require a separate test.

Evidence in snapshot · Written argument

[join-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/join-note.pdf) · [two-bit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/two-bit-note.pdf) · [mixed-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf)

**Assessment** Open under the stated hypotheses.

The Bockstein framework of [Hatcher, §3.E](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=312) supplies a test once the marker lattices are known. Arbitrary modules with nonzero classes, including J03, miss full observation. Pairing the hidden arms in that construction increases the number of required words without increasing the number of signings.

By Corollary 2 of the join note, at least one finite positive marker height is needed for a new failure at a genuine cut. Search for a fully observed example with that property, then test both compatibility of the exact real scalar equations and incompatibility of the all-odd slope sets. Irreducible systems remain a separate question.

**Next test**

Find a finite positive marker height and test real and all-odd compatibility separately.

## J09

### Reading the cut from two bits of information

**Catalogue claim**

In a fully observed unique model a uniform oriented signing gives at least two bits of mutual information across every proper nonempty cut. Equality means that the readings on each side determine that side’s signs up to reversal. The mutual information equals the entropy of the signed scalar contribution. Changing just two readings at a time detects all equality cuts.

Evidence in snapshot · Written argument + Finite evidence

[two-bit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/two-bit-note.pdf) · [mixed-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf)

**Assessment** Direct common-information argument plus a model-specific equality test.

[Wang, Ishwar and Rane, §IV, Lemma 1, p. 3](https://shantanudrane.github.io/assets/docs/wang14itw.pdf#page=3) record the criterion for Gács–Körner common information to equal mutual information. Here the signed partial sum labels the components of the bipartite support graph. Each component is complete bipartite by exactness of the equation, and conditional uniformity gives independence. The mutual information is therefore its entropy.

Each side has uniform readings and at least one independent sign of orientation conditional on them. Their joint entropy is n, giving the lower bound two with equality precisely at one antipodal pair per side reading. Theorem 2 and Proposition 1 of *Two bits* identify this with two magnitudes and give a test using two-reading flips, which generate all changes on a fixed side. Check comparable tests for decomposable distributions with a prescribed parity marginal.

**Next test**

Compare decomposable distributions with parity marginals.

## J10

### The third pairing of four corners

**Catalogue claim**

For two crossing equality cuts all four corners are equality cuts. The third pairing has exactly four bits of mutual information. The cactus representation uses the theorem of Dinitz and Nutov. At excess two or three the cuts are intervals on paths of free links.

Evidence in snapshot · Written argument

[two-bit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/two-bit-note.pdf)

**Assessment** Classical representation, with an additional value computed for this sign model.

[Dinitz and Nutov, conditions C1–C2 and Theorem 3.1(i), p. 7](https://www.openu.ac.il/home/nutov/newmod.pdf#page=7) give the cactus precisely for corner closure with the diagonal excluded. Entropy submodularity accounts for corner closure of minimum cuts. Exclusion of the diagonal needs justification for this family.

Corollary 2 of *Two bits* contracts the four corners using Theorem 3. The two-site criterion forces four independent shared signs in the quotient. Either alternating side reads all four, hence there are exactly four bits and sixteen equiprobable levels. A cactus by itself only specifies which cuts minimize. Check other entropy models with the same minimum cuts for larger or smaller diagonal values.

**Next test**

Compare entropy models with the same minimizing cuts.

## J11

### Canonical tree from a sign table

**Catalogue claim**

For at least three sites the strong parity cuts determine a tree whose internal tables are signed cycles or irreducible systems. Matching two signs per edge recovers exactly the full table. Three wirings of the same fourteen-site factors give 18, 14 and 14 equality cuts.

Evidence in snapshot · Written argument + Finite evidence

[two-bit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/two-bit-note.pdf) · [mixed-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf)

**Assessment** Established tree of strong splits. The lift to intrinsic local sign tables is the extra claim.

[Dinitz and Nutov, Theorems 2.2 and 3.1](https://www.openu.ac.il/home/nutov/newmod.pdf#page=7) already organize noncrossing splits and local crossing models. [Kashyap, Theorem 3.4](https://arxiv.org/pdf/0711.1383#page=9) minimizes edge state spaces on a given tree for linear codes. The family of actual signs here can be nonlinear over the binary field.

Theorems 3–4 of *Two bits* equip each intrinsic node with a table and recover all rows by matching two signs on each edge. The step from consecutive two-site cuts to independently reversible signs is specific to this model. Section 7 shows that even the same underlying factors can yield 18, 14 or 14 equality cuts after different pairings. Compare canonical minimal realizations of nonlinear relations with four states per separator.

**Next test**

Search minimal tree realizations of nonlinear relations.

## J12

### Sharp cut count away from cycles

**Catalogue claim**

For n sites a cycle has n(n−1)/2 unordered parity cuts. Every noncycle has at most (n−5)(n−6)/2 + 6. Equality expands one site of a seven-site noncycle to a path with freely shared signs. The argument uses the classification through six.

Evidence in snapshot · Written argument

[two-bit-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/two-bit-note.pdf) · [seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf) · [unique-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/unique-note.pdf)

**Assessment** Extremal consequence of J11 plus the through-six classification.

[Dinitz and Nutov, Corollary 4.2, p. 12](https://www.openu.ac.il/home/nutov/newmod.pdf#page=12) already bound crossing families by n(n − 1)/2. The stronger bound follows quickly from counting in the canonical tree. With internal degrees d, the sum of d − 2 is n − 2. Each edge gives a strong cut and a cyclic node adds d(d − 3)/2 cuts. Thus the count is n − 1 plus one for each irreducible node plus the sum of (d − 2)(d − 1)/2 over cyclic nodes.

A noncycle needs an irreducible node, since adjacent cycles join to a cycle. Each irreducible node uses at least five units of the degree sum by the classification. Convexity gives the maximum with one such node of degree seven and all remaining units on one cycle, omitting the cycle at n = 7. The result is (n − 5)(n − 6)/2 + 6 as in Theorem 5. Check the classification and closure of cycle joins. The optimization then applies generally with any prescribed minimum irreducible degree.

**Next test**

Check the degree threshold and cycle closure separately.

## J13

### Independent replacement inside six rows

**Catalogue claim**

When six pinned indicators sum to zero over the binary field but their sum is nonzero modulo twice the solution lattice, any partition into three pairs admits independent replacements preserving the three binary differences. Each cell sees all four relative patterns. Lean checks the local exchange and pattern statements.

Evidence in snapshot · Lean component + Written argument

[paired-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf) · [ContactSextetMatch.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Combinatorics/ContactSextetMatch.lean)

**Assessment** Standard invariance once a Freiman identity is proved. The saturation of each pattern cell is an additional constraint.

The pair-sum identity in [Gowers, p. 7](https://arxiv.org/pdf/0811.3103#page=7) makes the sum of two values depend only on the binary pair difference. In the six-row study, Proposition 3, the target is the solution lattice modulo twice itself. The four-row sign argument verifies the needed identity, and independent replacement follows by addition.

The extra step uses all sixteen required column types up to complement. Fixing the first two differences leaves exactly four relative patterns. Failure forces all four in each cell, even after independent replacement. A four-arm cell then allows very little variation. Compare this step with exact covering arrays where replacing rows preserves a character, and distinguish the local Lean lemmas from the global existence of an obstruction.

**Next test**

Compare covering arrays stable under character-preserving row exchanges.

## J14

### How often a six-row failure must recur

**Catalogue claim**

On M = 2ᵐ inputs with m ≥ 4, a three-bit graph and a character bit satisfying the four-row identity have at least M/2 − 4 failures if they have any. The equality pattern is classified. At excess three a rank gap in a unique direct realization forces at least M − 14 failures for each nonaffine lattice character of the specified kind.

Evidence in snapshot · Written argument + Finite evidence

[paired-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf)

**Assessment** Candidate sharp counting and stability result. The basic six-point object is known.

[Czerwinski and Pott, Proposition 2.7, pp. 5–6](https://arxiv.org/pdf/2304.07906#page=5) give exactly the same six-point Sidon set in dimension four. Its fifteen pair differences cover every nonzero direction once. In the six-row study, Theorem 4, the normalized graph has at least three matching pairs among the other ten points in that four-space, plus at least eight per outside coset. Replacement gives 1 + 3 + 8(M/16 − 1) = M/2 − 4.

The further claims concern the equality pattern and the gap to at least M − 14 for other graphs at m ≥ 5. In direct systems the sparse exceptional pattern is excluded using the classical support-product inequality in [Meshulam, equation (2)](https://arxiv.org/pdf/math/0312407#page=2). Look for stability theorems counting six-term defects of Freiman homomorphisms on graphs with three output bits.

**Next test**

Search stability of six-term Freiman defects.

## J15

### A first dependence of arbitrary power-of-two size

**Catalogue claim**

For k = 2ᵖ with p ≥ 3 a sign system on k(k−1)/2 + 2p + 6 arms has k sign rows up to reversal and one realization per even word on p+1 observed pairs. Its first nonempty affine dependence of pinned indicators needs all k rows. It has an odd integer point.

Evidence in snapshot · Written argument

[paired-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf)

**Assessment** Classical slice rigidity explains the complete-graph part. The combined visible coding and odd witness are more specific.

In Proposition 4 of the six-row study the pair sums aᵢ + aⱼ form a Boolean degree-one function on the two-element subsets. [Filmus and Ihringer, Theorem 1.2, p. 2](https://arxiv.org/pdf/1801.06034#page=2) record the folklore classification. Their possibilities are constants, a coordinate or its complement. The mean here is 2/k, so only a coordinate survives when k ≥ 8. This is exactly the exclusion of extra sign rows. Connected edge columns already generate the even binary space.

The parity of the total number of edge columns and the extra visible coordinates are needed to produce the odd quarter-sum and the prescribed readings. A separate refinement during this review replaces the complete graph by a sparse connected graph while retaining these features. Check minimum-width constructions in the literature on Boolean linear functions on restricted slices.

**Next test**

Check minimum width for the same observed code and parity witness.

[Sparse construction and graph minimum](../working-notes/sparse.md)

## J16

### A product with an invisible direction must escape

**Catalogue claim**

At binary excess three every failing sextet requires a componentwise product involving a reading-preserving direction outside the binary span of differences. The factors are restricted as in the mixed-product theorem. The calculation uses 492 marked graph types and 108 after forgetting the mark.

Evidence in snapshot · Written argument + Finite evidence

[mixed-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf) · [paired-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf)

**Assessment** Candidate obstruction beyond product-code structure.

[Randriambololona, Corollary 2.36, p. 25](https://arxiv.org/pdf/1312.0022#page=25) gives the relevant stabilization and disjoint-support result. If products of gauge words remain in the binary span, they also remain pair-constant, so the gauge space is a unital Boolean algebra and splits into four disjoint groups at excess three.

Theorem 6 of the mixed-product study rules out closure of all products of a gauge with a member of G + W at every failing sextet. The four-group reduction alone does not imply this. The project also uses real equations, the six-row census with 492 marked and 108 unmarked types, and restrictions on attainable magnitudes. Check those finite reductions and compare with code conductors constrained by a separate real lift.

**Next test**

Review all 492 marked types and attainable magnitudes.

## J17

### Local affinity versus global affinity

**Catalogue claim**

Under closure of the gauge space under products into the binary span at excess three, any lattice character killing the all-ones vector is affine in the sign indicators on each of the specified reading cosets. The affine function can vary between cosets.

Evidence in snapshot · Written argument

[mixed-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf)

**Assessment** Conditional consequence of J16 plus exclusion of an eight-row exception.

The diameter-two step uses [Kleitman's theorem, recorded in Wu et al., Theorem 1.7](https://arxiv.org/pdf/2411.08325#page=3). Under product closure within the gauge, each selected slice in Theorem 7 of the mixed-product study has indicator differences in the subspace U of internal changes. Theorem 6 therefore rules out a sextet there. The diameter argument leaves only the eight-row case, which requires its own sign argument.

Affinity refers to the indicators on each slice. It permits coefficients varying by slice. A global extension requires that the prescribed values respect all dependencies among differences across slices. Compare local Freiman extension on a union of cosets and test this cross-slice compatibility directly.

**Next test**

Check dependencies crossing different slices.

## J18

### A quarter of classes must vary

**Catalogue claim**

Under the gauge hypotheses of the mixed-product note, if one class admits two absolute scalar contributions, at least a quarter do. Below one half only two forms are possible. The constant case is characterized by free shared signs. The exterior supplies a separate dimension bound on changes of active blocks.

Evidence in snapshot · Written argument

[mixed-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf)

**Assessment** Candidate conditional classification with elementary counting after the structural reduction.

[Meshulam, equation (2), p. 2](https://arxiv.org/pdf/math/0312407#page=2) bounds support by Fourier sparsity. Theorems 8–10 of the mixed-product study exploit more information. When gauges restrict to one reversal on the selected sites, a zero block aggregate is absent or a single affine coset. If more than half the classes are constant, dependent active labels are excluded. For independent labels the constant classes are points of an affine space supported in just one block.

Equation (MF) then bounds their number by a sum of powers of two with a dimension cost. Below one half variable, the two-label family gives fraction 1/2 − 2^(−h−1) for h ≥ 1, and the three-label family gives one quarter. The latter is excluded at excess three under the additional gauge closure. These are necessary forms. Check realizability and the separate dimension bound using exterior parts that cannot contribute zero.

**Next test**

Check realizability of the two-label family and the exterior rank bound.

## J19

### Weight bound from a covering radius

**Catalogue claim**

For a binary linear code, an upper bound on the covering radius bounds the mean of λ raised to the Hamming weight for 0 < λ ≤ 1. The estimate uses the ratio of the ordinary and λ-weighted volumes of the same Hamming ball.

Evidence in snapshot · Written argument

[mixed-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf)

**Assessment** Short elementary inequality. The leader structure is classical. Priority for the exact weighted ratio remains unresolved.

[Borges-Quintana, Borges-Trenard and Martínez-Moro, §3.1, p. 6](https://arxiv.org/pdf/1705.06609#page=6) discuss the binary order-ideal property. One can bypass tie-breaking in Lemma 3 of the mixed-product study. Let tⱼ count quotient cosets at distance j. From each level j + 1 coset at least j + 1 coordinate flips go down. From each level j coset at most m − j go up. Count flips with multiplicity, even for equal syndromes. Thus tⱼ divided by the size of layer j is nonincreasing.

The leader weight distribution is consequently stochastically smaller than that of the uniform radius-d ball. Adding an independent uniform codeword to a uniform leader gives a uniform cube point. Submultiplicativity of the inverse weight factor now gives the displayed bound for 0 < λ ≤ 1. The same argument works over larger fields by counting (q − 1)(m − j) possible upward changes. Search earlier weighted sphere-covering bounds and MacWilliams transforms of the dual weight enumerator.

**Next test**

Search weighted covering bounds and dual MacWilliams formulations.

## J20

### How large can an excess-three obstruction be?

**Catalogue claim**

Suppressing free shared pairs reduces the search for a rank gap to 11–115 sites. Permitting the specified redrawing of trees with degree parities preserved gives 11–92. Both reductions preserve the rank gap and integer parity. A rank gap alone need not witness a parity failure in the hidden-arm setting.

Evidence in snapshot · Written argument + Finite evidence

[paired-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf) · [mixed-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/mixed-note.pdf)

**Assessment** Candidate quantitative reduction depending on project-specific finite exclusions.

[Randriambololona, §1](https://arxiv.org/pdf/1312.0022#page=3) supplies the product-code language. J19 supplies a weighted bound. Theorem 18 of the mixed-product study identifies one code for which coverage controls the covering radius while product ranks constrain its weight enumerator. This simultaneous application is the key comparison. It improves the earlier upper bound of 145.

The lower limit eleven comes from Theorems 1–2 of the six-row study. Suppressing freely reversible shared pairs gives at most 115 sites. Allowing the specified degree-parity-preserving redrawings gives 92. These are search bounds for rank gaps. Neither is an existence result, and either reduction requires its own preservation argument. Recompute the finite optimization and compare the code parameters with linear-programming bounds for covering codes.

**Next test**

Recompute the finite optimization with covering-code bounds.

## J21

### Recovering the signs by choosing whole rows

**Catalogue claim**

Under unique lifting, a basis method reconstructs the table with d adaptive probes for real dimension d. With at most R sites after free suppression the randomized method uses O(R² log n) probes in expectation. At bounded binary excess the optimal expected order is logarithmic, while a fixed list for every labelled cycle needs at least n probes. One probe gives a whole signing up to reversal.

Evidence in snapshot · Written argument + Finite evidence

[seven-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/seven-note.pdf)

**Assessment** Elementary basis strategy and information lower bound. The bounded-excess reconstruction and fixed-list separation merit targeted comparison.

[Gutin, Muciaccia and Yeo, §1, p. 1](https://arxiv.org/pdf/1204.4368#page=1) formulate test cover with a fixed family of identifying attributes. Here a chosen even word returns an entire signing up to reversal. Uniqueness permits probing a reading missing from the current real span until a basis has been obtained. This uses d probes to obtain a basis and need not minimize probes for inference.

Theorem 5 of the seven-site study combines a bound R after free suppression with adaptive tests, giving expected O(R² log n) probes. Counting labelled cycles gives a logarithmic lower bound. A fixed list of fewer than n readings admits a segment of common even parity and two distinct cycles producing the same observations. Compare learning a hidden cycle from full path-sign responses. Preserve the distinction between probe count and potentially exponential decoding time.

**Next test**

Compare hidden-cycle inference using whole path-sign responses.
