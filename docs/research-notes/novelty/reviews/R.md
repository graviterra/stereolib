# R · Symmetry, correlations and common registration

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## R01

### How many draws identify a ring population?

**Catalogue claim**

For a rational reference distribution on any finite dihedral action, exact joint orbit laws identify it against real competitors. Sharp worst-case orders are 10 over all sizes, 8 over odd sizes and 4 over odd prime powers. These are moment orders, not sample sizes.

Evidence in snapshot · Written argument + Finite evidence

[dihedral-populations-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/dihedral-populations-note.pdf) · [ring-populations.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/ring-populations.md)

**Assessment** Strong candidate for sharper worst-case bounds, including a broader competitor class.

[Pebody’s published abstract](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/reconstructibility-of-finite-abelian-groups/AC34CE37E4EADC905C023A24E93C9951) distinguishes set and multiset reconstruction. [Radcliffe and Scott, Theorems 3–4, especially p. 13](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf#page=13) give an action reduction and a multiplicative bound for normal extensions. Applying a cyclic multiset bound of six and an orientation choice gives twelve for rational competitors. Cumulative without-replacement counts and with-replacement moments are related by the triangular change from falling factorials to powers after clearing denominators. This argument alone cannot clear an arbitrary real competitor.

[Project Theorems 1–2 and §3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/dihedral-populations-note.pdf) claim 10 generally, 8 for odd n and 4 for odd prime powers on arbitrary finite dihedral actions with a rational reference. These are worst cases over the stated classes. The prime-power lower bound uses a free orbit. [Simon, Proposition 2.23, p. 80](https://publications.rwth-aachen.de/record/698365/files/698365.pdf?subformat=pdfa#page=80) treats the regular action of Dₙ for n an odd prime power. For the odd prime p dividing n, some colour must occur on rotations and reflections with counts unequal even up to sign modulo p. He obtains recovery from the coloured three-deck, or numerical correlations after a suitable recoding. Check the shared orientation argument for overlapping frequency lists and the explicit witnesses of lengths 1,050 and 17,325. Obtain Pebody’s full case table before claiming that twelve was the best prior general bound.

**Next test**

Check frequency-list orientation, sharp witnesses and Pebody's full case table.

## R02

### A mirror needs seven signs, a pair eight

**Catalogue claim**

For the specified signed dihedral action, a mirror can require order seven and an arbitrary pair order eight. A 720-site mirror attains seven. Ordinary binary decks up to rotations and reflections also have sharp universal order eight in the reconstruction study.

Evidence in snapshot · Written argument + Finite evidence

[intrinsic-signs-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/intrinsic-signs-note.pdf) · [orient-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/orient-note.pdf) · [symmetry-and-counting.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/symmetry-and-counting.md)

**Assessment** Conditional upper-bound transfer with specific sharpness candidates. Three actions need separate statements.

[Babanskyy’s Hexagon submission, Theorem 1.4, p. 3](https://hexagonmath.org/pdf/2610.00616v1) concerns one binary subset under translations. The author explicitly describes a [candidate proof](https://www.oleksiybabanskyy.com/). If four cyclic moments suffice, symmetrizing a vector of such readings and its outer square recovers the unordered pair of orientations through eight. A commuting mirror negating all raw signs cannot first differ at an even degree. The [signed study, §§3–4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/intrinsic-signs-note.pdf) supplies a 720-site signed mirror witness for seven and a multi-feature pair for eight. The [ordinary one-word dihedral lower bound, Theorem 4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/orient-note.pdf) is a separate claim. Audit the two lower constructions independently of the cyclic proof and distinguish sign-changing reversal from ordinary reflection.

Additional reference · [Babanskyy Theorem 1.4](https://hexagonmath.org/pdf/2610.00616v1#page=3)

**Next test**

Audit sign-changing reversal, ordinary reflection and multi-feature witnesses separately.

## R03

### Odd observations and simultaneous cyclic recovery

**Catalogue claim**

Odd cyclic correlations through three detect a shift to the mirror. Through seven they recover a binary array unless both admit mirror shifts, with the precise alternative in Theorem 3. All correlations through four align multiple features by one shift.

Evidence in snapshot · Written argument

[intrinsic-signs-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/intrinsic-signs-note.pdf)

**Assessment** Direct overlap on one binary subset. The simultaneous and selective-mirror statements deserve separate proof review.

[Keleti and Kolountzakis, Corollary 1.1, p. 5](https://arxiv.org/pdf/math/0603415#page=5) classify orders where three determine all subsets up to translation. [Babanskyy, Lemma 1.2 and Theorem 1.4](https://hexagonmath.org/pdf/2610.00616v1) explicitly relates cumulative and ordered decks, then proposes the universal upper bound four. The submission is dated [29 October 2026](https://hexagonmath.org/users/user_d648a286-e70c-40f6-a07f-cfa776e78dcc), before the dated project notes. The [project, Theorems 1–3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/intrinsic-signs-note.pdf), credits that source and adapts the argument.

For several ±1 channels, pairwise cross spectra give one phase on the union of supports. Check the dyadic projection and phase-gluing argument for disjoint channels. The odd test counts factors from the channels negated by the mirror. Vanishing through degree three is claimed to detect a mirror shift. Appending a common nonzero odd product of degree at most three to any even product through four then proves the seven bound. The exceptional alternative permits a different mirror shift for each array.

**Next test**

Verify dyadic projection and shared phase gluing on disjoint channels.

## R04

### A unique hardest pair on a branched substituent

**Catalogue claim**

On a complete binary fork of height h, the largest first separating order is h+1. Exactly one unordered pair attains it. Its ordered leaves are a Thue–Morse prefix and complement. Path averages become Walsh coefficients.

Evidence in snapshot · Written argument + Finite evidence

[intrinsic-forks-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/intrinsic-forks-note.pdf)

**Assessment** Standard Walsh argument after a specific signed-action reduction.

[O’Donnell, *Analysis of Boolean Functions*, §§1.2–1.4](https://arxiv.org/pdf/2105.10386) gives the parity basis. In [project Theorem 1](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/intrinsic-forks-note.pdf), canonical daughter order converts a leaf and selected ancestor signs into one Walsh coefficient. If all coefficients except full parity agree, two different Boolean words must be parity and its negative. The binary digit-sum description is the [classical Thue–Morse sequence](https://oeis.org/A010060). The nontrivial test is that no shorter product combining several branches distinguishes that pair. Verify this lower bound under the full internal exchange group before extending beyond perfect forks.

**Next test**

Verify lower bound under all internal exchanges.

## R05

### Composing local and global orders

**Catalogue claim**

For the specified cells of order p, cyclic outer registration gives sharp pair and mirror bounds 4p and 4p−1. Two cosets give 8p for a pair. The mirror bound is 8p−1 for even p and max(7p,8p−5) for odd p.

Evidence in snapshot · Written argument

[composite-rings-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/composite-rings-note.pdf)

**Assessment** Multiplicative upper bounds have a prior mechanism. Odd-degree mirror improvement and attaining examples are the key candidates.

[Radcliffe and Scott, Theorem 4](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf#page=13) provide the analogous product rule for normal extensions. [Project Theorem 3, §4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/composite-rings-note.pdf) assumes binary polynomials of degree at most p separating the orbits of the normal subgroup, with cyclic or two-coset outer action. Substitution into R03 costs at most 4p, and taking second moments of the two orientations costs 8p. Global negation saves one degree for a mirror. The claimed odd-p two-coset improvement to max(7p, 8p−5) uses the additional disjoint supports of the even and odd parts of each binary feature. Check that argument when the features have mixed mirror parity, then check matching lower bounds under all raw products. The construction uses unrestricted numbers of cells and functions.

**Next test**

Check disjoint supports of even and odd parts and all raw lower-bound products.

## R06

### When four entire features are indispensable

**Catalogue claim**

The least worst-case number of scalar tracks proving nonregistration is 1 for one site, 2 for primes, 3 for higher prime powers or twice an odd prime, 4 otherwise. Binary tracks suffice. Twelve is the first four-track length.

Evidence in snapshot · Written argument + Finite evidence

[cyclic-registration-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cyclic-registration-note.pdf)

**Assessment** Known uniform upper bound with a candidate exact length classification.

[Domokos, Propositions 7 and 8, pp. 8–9](https://arxiv.org/pdf/math/0511300#page=8) proves a cyclic coset bound of two and a binary-dihedral bound of four. The latter descends to the ordinary dihedral quotient by lifting cosets. For scalar tracks, each orientation gives simultaneous congruences. The [length table and binary witnesses, pp. 1–2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cyclic-registration-note.pdf) distinguish 1, primes, higher prime powers or twice odd primes, and remaining lengths. An anchor of period divisible by all others leaves only two orientation obstructions. At prime order the two possible maps form edges of a bipartite graph, so pairwise intersections suffice. Verify the sharp examples at twice an odd prime square and compare with Helly dimensions restricted to stabilizers of binary colourings. Partial tracks need a different statement.

**Next test**

Compare restricted coset Helly dimensions and verify twice odd prime squares.

## R07

### Spacing can delay the first local difference

**Catalogue claim**

If unoriented window multisets first differ at width d, uniformly spacing old symbols k apart with one common filler moves the first difference to 1+k(d−1). The filler can already occur.

Evidence in snapshot · Written argument + Finite evidence

[registration-distance-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/registration-distance-note.pdf)

**Assessment** Elementary identity in a known framework. The result with a previously used filler is a useful refinement.

[Saarela, pp. 1001–1002](https://amsaar.gitlab.io/articles/sa16fi.pdf) studies equivalence by factor multiplicities. The [project’s circular two-direction version, pp. 1–2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/registration-distance-note.pdf) follows by partitioning windows by starting residue modulo k. At width 1+k(d−1), exactly one residue sees d old entries. Every other residue contributes equal counts on both sides. Sampling fixed positions is injective on that first residue even if the filler is an old symbol. The absolute count difference survives and normalized total variation falls by k. Check earlier uniform-morphism results on cyclic factor spectra before claiming priority.

**Next test**

Compare uniform morphisms of cyclic factor spectra.

## R08

### Generic and exact reconstruction are different tests

**Catalogue claim**

The population questions quantify over rational inputs, including exceptional ones, while the binary questions constrain the alphabet. Generic recovery for real signals cannot alone settle the sharp worst cases.

Evidence in snapshot · Written argument

[dihedral-populations-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/dihedral-populations-note.pdf) · [intrinsic-signs-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/intrinsic-signs-note.pdf)

**Assessment** Scope clarification. This comparison is already inherent in the published hypotheses.

[Edidin and Katz, Theorem 2.6, p. 5](https://arxiv.org/pdf/2408.09599#page=5) separate generic complex orbits in the standard dihedral representation with invariant tensors through three. [Simon, Proposition 2.23](https://publications.rwth-aachen.de/record/698365/files/698365.pdf?subformat=pdfa#page=80) imposes a particular arithmetic condition. Neither hypothesis covers every rational law on every finite dihedral set. A generic open set may also miss the exceptional binary words relevant to R02. Compare the project’s lower witnesses with each source’s exact representation, genericity and alphabet assumptions. Keep moment order separate from the number of experimental samples.

**Next test**

Check representations and quantifiers, keeping sample count separate.

## R09

### The smallest isotope support on cubane

**Catalogue claim**

In the binary vertex-layer model, chirality requiring all four distance layers needs ten marks. A 4+2+2+2 distribution attains it. Erasing any entire layer restores a mirror match.

Evidence in snapshot · Written argument + Finite evidence

[cubane-isotope-chirality-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cubane-isotope-chirality-note.pdf)

**Assessment** Known cubane counts. The deletion-minimal four-layer problem is a specific candidate.

[Fujita, 2012, Tables 2–3](https://match.pmf.kg.ac.rs/electronic_versions/Match67/n1/match67n1_5-24.pdf) and [Fujita, 2022, Tables 2 and 6](https://match.pmf.kg.ac.rs/electronic_versions/Match88/n2/match88n2_239-318.pdf) treat cubane colour and ligand assignments. The latter Table 2 row 8 already compares the actions on the composition with five equal sites, one other achiral site and one enantiomorphic pair. The [project’s ten-mark proof, p. 2](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cubane-isotope-chirality-note.pdf) instead requires chirality with all four layers and an improper witness after deleting any one. Distinct deletion witnesses exclude singletons and force two-mark layers onto body diagonals. Three named diagonals then require an endpoint tetrahedron to break inversion. Re-enumerate stabilizer intersections for the 256 unordered indexed layer families and compare with minimal distinguishing colourings. Arm conformations remain free.

**Next test**

Re-enumerate the 256 families and compare minimal distinguishing colourings.

## R10

### Large order of a mirror correspondence

**Catalogue claim**

Directed cyclic branched glucans admit mirror tests via residue and branch types. In families of alternating D/L rings even the shortest order of a returning mirror correspondence grows without bound.

Evidence in snapshot · Written argument + Finite evidence

[glycan-mirror.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/glycan-mirror.pdf)

**Assessment** Classical necklace arithmetic applied to a directed port-preserving molecular graph.

[Palmer and Robinson, Theorem 2 and necklace discussion](https://msp.org/pjm/1984/110-1/pjm-v110-n1-p20-s.pdf#page=4) treats self-complementary colourings under a group. [*Necklaces, Self-Reciprocal Polynomials, and q-Cycles*, Theorem 4](https://onlinelibrary.wiley.com/doi/10.1155/2014/593749) treats self-complementary primitive rotation orbits. With a changed label, a mirror shift has order two modulo the least word period P. Its lifts are odd multiples of P/2, so the least permutation order is twice the largest power of two dividing n/P. Alternation on a power-of-two cycle immediately realizes unbounded order.

The [project note, pp. 2–3](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/glycan-mirror.pdf) reduces addressed branches and donor-preserving cyclic scaffolds to those rotations. Check that the atom graph forces the asserted residue and port decomposition on every admitted scaffold. An arbitrary reversal can exchange donor and acceptor roles. The order bound concerns a permutation of sites.

**Next test**

Check forced port preservation and exclusion of reversal.

## R11

### Graph-to-name inversion for cyclic sugars

**Catalogue claim**

For two decorated aldohexopyranose residues the reader treats 128 choices per residue and 8,256 unordered pairs. The substantive test is round-trip discrimination of the configurations, beyond the elementary orbit count.

Evidence in snapshot · Finite evidence

[cyclic-glucan-names.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cyclic-glucan-names.pdf) · [glucan-prefix-scope.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/glucan-prefix-scope.md)

**Assessment** Elementary inventory count and a specific software round-trip contribution.

[IUPAC carbohydrate recommendations, 2-Carb-37.4](https://iupac.qmul.ac.uk/2carb/37.html) already address cyclic oligosaccharide names. In the [project note, pp. 1–4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cyclic-glucan-names.pdf), intrinsic locants on each carbon path give four acceptor choices and 32 configurations. Taking unordered pairs with repetition yields 128 × 129 / 2 = 8,256. Since each residue has a distinct mirror, exactly 64 pairs are fixed under reflection and 4,096 enantiomer pairs remain. The evidence worth testing is recovery by OPSIN 2.10.0 for all two-residue substitutive names under atom renumbering. The note reports parser limits at larger sizes. Parser acceptance cannot establish preferred-name status or physical feasibility.

**Next test**

Replay OPSIN independently with renamed atoms and distinguish preferred nomenclature.
