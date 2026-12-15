# G · Graph actions and counting complexity

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

## G01

### Realizing every binary exchange space in carbon

**Domain.** Take at least one row. The size bound discards unused columns.

**Catalogue claim**

For any binary matrix B a bridgeless degree-two-or-three carbon graph realizes exactly im B on individually fixed CH sites. Size is linear in output sites plus nonzero entries, with no isotope tags.

Evidence in snapshot · Written argument

[composite-rings-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/composite-rings-note.pdf) · [moving-sites-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/moving-sites-note.pdf)

**Assessment** Construction candidate.

[Cai–Fürer–Immerman gadget, Fig. 4.1 and adjoining lemma](https://publications.rwth-aachen.de/record/775652/files/775652.pdf#page=52) and [Sabidussi](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/graphs-with-given-group-and-given-graphtheoretical-properties/11C54FCF88D5C860650808B200EA8727)

The even-flip relation is a known parity gate. It gives the local XOR operation, and general group realization explains why an abstract group is possible. The stronger statement in Moving Sites, Theorem 10, realizes a prescribed image on individually fixed sites in a simple bridgeless carbon graph, without colours and with a linear size bound. The distinction matters because a gadget can have unintended automorphisms.

**Next test**

Trace the cost of encoding distinct ports without colours and test for a global interchange of isomorphic gadgets. Search also under multipedes and parity gadgets.

## G02

### Which moving actions can be built?

**Catalogue claim**

A local subgroup and stabilizer test characterizes the specified global signed permutation actions on sites. The note gives sharing costs for odd abelian actions and bounds when heavy degree is three.

Evidence in snapshot · Written argument

[moving-sites-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/moving-sites-note.pdf)

**Assessment** Characterization candidate.

[Luks, §§2–3](https://ix.cs.uoregon.edu/~luks/iso.pdf#page=3) and [Sabidussi](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/graphs-with-given-group-and-given-graphtheoretical-properties/11C54FCF88D5C860650808B200EA8727)

Luks supplies the necessity mechanism by fixing an edge and looking at successive layers. A realization of the abstract group leaves the local action undetermined. The project asks for a subgroup of the product of a site stabilizer and a port group with specified image and kernel, then claims the converse with no bridge. The odd abelian sharing cost is a separate optimization.

**Next test**

Compare with prescribed permutation representations of graph automorphisms and local action diagrams. Check invisible kernels and the chain condition for exceptional ports.

## G03

### Smallest trivalent S₆ action

**Catalogue claim**

With only CH readings, an effective S₆ requires at least 15 measured and 30 heavy vertices at maximum degree three. Equality forces the Tutte–Coxeter graph with one part measured. Compare the 30-site census of 746,708 orbits.

Evidence in snapshot · Written argument + Finite evidence

[moving-sites-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/moving-sites-note.pdf)

**Assessment** Extremal candidate and census.

[Exoo and Jajcay, Dynamic Cage Survey, §2.1.4, p. 9](https://www.combinatorics.org/files/Surveys/ds16/ds16v3-2013.pdf#page=9) and [Luks, §2](https://ix.cs.uoregon.edu/~luks/iso.pdf#page=3)

The 30-vertex cubic graph and its 1,440 automorphisms are established. The new comparison is with all possible effective S₆ actions preserving selected sites. The lower bound on the measured orbit follows quickly from the stabilizer having order dividing 3 times a power of two and dividing 720. Forcing the second 15 vertices and the specific incident structure needs a separate argument. The 746,708 census uses the whole group on both parts.

**Next test**

Classify index-15 stabilizers up to the outer automorphism, check the hand character in both cases and redo the signed Burnside count before relying on the order-six census.

## G04

### Odd index and amplification

**Catalogue claim**

The all-sign mirror invariant u is unchanged on passage to a subgroup of odd index. Block iteration produces bridgeless degree-three families with the two orders growing as 3ᵏ and 5ᵏ on 6ᵏ sites.

Evidence in snapshot · Written argument

[moving-sites-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/moving-sites-note.pdf)

**Assessment** Known transfer with extension candidate.

[Relative transfer, Definition 2.4.1](https://pure.manchester.ac.uk/ws/portalfiles/portal/86865452/FULL_TEXT.PDF#page=20) and [orbit recovery via invariants](https://www.sciencedirect.com/science/article/pii/S1063520323000465)

An odd-index coset sum of an odd-valued invariant remains odd, has no greater degree and still changes sign under a commuting mirror. This part follows directly from transfer. The less automatic claim is exact multiplication of the odd-valued degree under independent signed blocks, paired with the weaker nonvanishing degree and an example growing at two different rates.

**Next test**

Check the lower bound for arbitrary integer-valued witnesses after block substitution. Compare polynomial composition theorems and valuations at two.

## G05

### A finite action inside an alkene library

**Domain.** The group acts on a finite nonempty set.

**Catalogue claim**

Every finite group action is represented on an invariant library of binary alkene relations on one connected graph under the specified labeling convention.

Evidence in snapshot · Written argument

[finite-actions-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/finite-actions-note.pdf)

**Assessment** Realization candidate.

[Frucht, cubic graph realization](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/graphs-of-degree-three-with-a-given-abstract-group/B48C02E2284BC03ADB716B0D984220C7) and [Radcliffe–Scott, §§1–2](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903)

Encoding x by the function g ↦ label(g⁻¹x) is the standard equivariant embedding into a shift. At the identity it is injective, so all tuple transporters follow. The project-specific work realizes that regular action as the full constitutional automorphism group of one degree-two-or-three bond-labelled graph and puts the words on its alkenes. A nonfaithful library can still have a faithful underlying graph.

**Next test**

Check for reversals of a coded block or extra permutations of identical blocks. Distinguish a chosen invariant library from all states admitted by a stereochemical procedure.

## G06

### Only maps matching occupied states are needed

**Domain.** The populations are explicitly listed with rational weights. The same transporter must have a consistent name across the lists.

**Catalogue claim**

Under polynomial enumeration of transporters on occupied states one can determine the separating order efficiently. A separate extremal formula gives the largest order and smallest attaining group for a multiplicity profile.

Evidence in snapshot · Written argument

[finite-actions-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/finite-actions-note.pdf)

**Assessment** Prior theorem with application.

[Liebler–Zimmermann, Theorem 4.4](https://ftp.gwdg.de/pub/EMIS/journals/JACO/Volume4_1/g41mhn2286949m94.fulltext.pdf#page=16) and [Bandeira et al.](https://www.sciencedirect.com/science/article/pii/S1063520323000465)

The minimum support of a Specht codeword and column alternation already explain the factorial product in the profile result. A difference of two orbit measures has support at most twice the group order. The conversion to the smallest attaining group and a comparison using only transporters between occupied states are the specific contributions to test. The polynomial claim assumes that all these maps can be listed consistently in polynomial time.

**Next test**

Derive the degree formula directly from the orbit filtration and compare the algorithm with sparse moment comparison. Test large stabilizers, where the input promise can fail.

## G07

### Exact cover in the first detectable difference

**Catalogue claim**

Twin-path populations recover indexed exact-cover counts at a prescribed order. Even three sites per class and three classes per site give an NP-complete difference decision and #P-hard exact total variation under Turing reductions.

Evidence in snapshot · Written argument + Finite evidence

[twin-branches-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/twin-branches-note.pdf)

**Assessment** Reduction candidate.

[Berlekamp, McEliece and van Tilborg](https://authors.library.caltech.edu/records/aw9vs-ann16) and [restricted exact cover background, p. 20](https://docserv.uni-duesseldorf.de/servlets/DerivateServlet/Derivate-65541/diss_ohne_paper_a2b.pdf#page=20)

Finding a small binary solution and exact cover with bounded incidence already have hard decision versions. The additional reduction represents a cover by a first detectable order of two explicitly described populations. Computing the precise total variation adds a counting problem. Decision hardness alone says nothing about its multiplicity.

**Next test**

Track the multiplicity of each indexed cover through every regularization gadget and the bit size of the probabilities. Keep the Turing reduction distinct from a parsimonious reduction.

## G08

### Covers from fixed, moving and linked sites

**Catalogue claim**

A scaled squared mirror difference on fixed sites counts covers. With all measured sites moving, covers correspond to rotation classes of products. Linked chairs give unique extensions after one reference is fixed.

Evidence in snapshot · Written argument + Finite evidence

[composite-rings-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/composite-rings-note.pdf) · [moving-sites-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/moving-sites-note.pdf) · [diamond-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/diamond-note.pdf)

**Assessment** Three reductions to audit.

[CFI even flips](https://publications.rwth-aachen.de/record/775652/files/775652.pdf#page=52) and [Radcliffe–Scott on reconstruction under actions](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903)

Parity constraints and orbit counting are classical. The fixed-site formula weights each surviving squared mirror difference by four. In the moving construction the extra odd rotation of length ℓ gives a factor ℓ in the stated identical-section case. Unique extension after fixing a reference in the linked-chair model is a third claim. None of these scale factors follows just from existence of a cover.

**Next test**

For a small incidence matrix enumerate covers, products and stabilizers separately, including repeated indexed classes and a case with no cover.

## G09

### The price of reversing local frames

**Domain.** The fixed-phase comparison assumes a nonzero phase. The extra six applies only at odd check size.

**Catalogue claim**

In the ternary route construction the fixed-phase cost of a check of size d is 2d plus six for odd d, minimized over distinguishing checks. One fixed library changes its first difference from 12 to 16 when reversal permissions change.

Evidence in snapshot · Written argument + Finite evidence

[ternary-rings-note.pdf](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/ternary-rings-note.pdf)

**Assessment** Quantitative candidate.

[Orbit moments](https://www.sciencedirect.com/science/article/pii/S1063520323000465) and [Fourier coordinates for finite group models](https://www.sciencedirect.com/science/article/pii/S0021869311002900)

Annihilator tests for translations and cancellation of forbidden characters are familiar. The extra six draws for an odd check are a cost of transmitting orientation subject to the library constraints. The fixed-phase comparison of two reversal groups in Theorem 3 differs from the two-phase threshold 6 + 2d for one group. The minimum for the former is over checks that actually distinguish the groups.

**Next test**

Look for weighted zero-sum sequences with inversions. Independently enumerate correlated subgroups and include the no-distinguishing-check case before generalizing the 12 and 16 example.
