# L · Linked rings and alkene circuits

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

The first four claims concern spatial embeddings and computed observables. The last four concern local frame patterns, graph symmetries and data exchange. A frame count by itself cannot establish an isolable molecule.

## L01

### Unbounded multiplicity at fixed E or Z

**Catalogue claim**

For each M ≥ 0 a labelled constitution with 12M+10 carbons per ring has at least 2M+1 polygonal embeddings at each fixed letter. One C₆₄ skeleton has at least 49 per letter. A Whitehead example uses more than linking number.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[alkene-whitehead-stereochemistry.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-whitehead-stereochemistry.md) · [alkene-oriented-ring-linking.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-oriented-ring-linking.md)

**Assessment** Candidate quantitative construction. Topological stereoisomerism, the use of oriented ring sequences and polynomial mirror tests all predate the example.

[Pairault et al.](https://pubmed.ncbi.nlm.nih.gov/37169983/) discuss orientation of catenane rings by atom sequences and its limitations. [Kauffman, Proposition 2.7](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kauffmanjones.pdf#page=5) gives the mirror law. In particular a chiral link may have zero ordinary linking number, as in the [Whitehead tabulation](https://mathworld.wolfram.com/WhiteheadLink.html).

The [project construction](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-whitehead-stereochemistry.md) joins two cycles by a distinguished C=C and uses one adjacent isotope per cycle to order its two arms. Retaining that local frame permits a lower bound of 2M+1 configurations on cycles of length 12M+10 for every M≥0, separately at E and Z. This grows the graph. The 32+32 result is **separate**, with 47 distinct rational evaluations plus the two Whitehead values. Only seven per letter use the selected relaxed parent geometries and mirrors. The family witnesses a joint constraint on size, substitution and letter. Compare minimum-stick links with a prescribed joining edge and fixed endpoint frame.

**Next test**

Compare minimum-stick links with a prescribed joining edge and fixed endpoint frame.

## L02

### Beyond Jones and Conway

**Catalogue claim**

For each m positive at least m+1 embeddings on one specified labelled graph agree on the alkene letter, signed linking number, oriented Jones and Conway polynomials, including the individual ring polynomials.

Evidence in snapshot · Written argument

[mutant-ring-polynomials.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/mutant-ring-polynomials.md)

**Assessment** Direct topological precedent. The explicit labelled embedding is the narrower result.

[Kanenobu, Theorem, p. 159](https://www.ams.org/journals/proc/1986-097-01/S0002-9939-1986-0831406-7/S0002-9939-1986-0831406-7.pdf#page=2) gives infinite polynomial coincidences even with distinct Alexander modules. The Kinoshita–Terasaka and Conway genus distinction also predates this work. See [Ozsváth and Szabó, Theorems 1.1–1.2 and the discussion of Gabai](https://arxiv.org/pdf/math/0303225#page=3).

[The construction](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/mutant-ring-polynomials.md) puts j Conway and m−j Kinoshita–Terasaka summands on one component of an oriented Hopf pair, away from the labelled double bond. Connected-sum multiplicativity preserves both selected polynomials, and genus additivity gives 2m+j for the decorated ring while the other remains unknotted. Linking and the immediate isotope test stay fixed. This gives m+1 distinguishable embeddings on a common sufficiently subdivided graph for each m. Kanenobu's alternative keeps even the common polynomial and genus independent of m. No unbounded family on a fixed finite polygon count follows. Check spatial handcuff graphs with local knots and prescribed endpoint labels.

**Next test**

Check spatial handcuff graphs with local knots and prescribed endpoint labels.

## L03

### Higher linking and the carrier of a thread

**Catalogue claim**

Borromean and four-ring Brunnian examples can require all components. A related model distinguishes which local centre carries a thread when local assignments match. Explicit isotopies test which labels obstruct mirror exchange.

Evidence in snapshot · Written argument + Finite evidence

[borromean-alkene-configurations.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/borromean-alkene-configurations.md) · [brunnian-alkene-chains.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/brunnian-alkene-chains.md) · [correlated-ring-stereochemistry.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/correlated-ring-stereochemistry.md) · [linked-ring-mirror-isotopies.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/linked-ring-mirror-isotopies.md)

**Assessment** Candidate molecular interpretation of classical invariants.

[Milnor](https://doi.org/10.1515/9781400879915-022) provides the underlying invariants. [Meilhan, §§3.2–3.3 and Theorem 3.8](https://arxiv.org/pdf/1812.03319#page=4) gives examples, orientation symmetries and the nonrepeating-index result. [Tauber, p. 597 and fig. 13](https://nvlpubs.nist.gov/nistpubs/jres/67A/jresv67An6p591_A1b.pdf#page=7) already discusses mirror superposability of the bare Borromean set.

In the [three-ring](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/borromean-alkene-configurations.md) and [four-ring](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/brunnian-alkene-chains.md) chains the shorter interior arcs and same-side end pairings supply the missing directions and order. Reversing the chosen start reverses order and orientations together, so the two signs cancel. Ambient reflection contributes (−1)ⁿ⁻¹ for this leading n-component invariant. Thus the triple sign distinguishes configurations without certifying hand, while the four-ring sign can certify hand. The latter's graph-only extension requires its additional structural marks. The [threaded meso assembly](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/correlated-ring-stereochemistry.md) uses the correlation between a particular link and the R or S host. [Mechanical desymmetrization](https://doi.org/10.1039/C8CS00097B) is established. The [isotope iff](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/linked-ring-mirror-isotopies.md) for the specified linked backbones uses explicit motions in the reversible case. Oriented linking alone supplies only the obstruction direction. Compare Milnor invariants of spatial handcuff chains, indexed component symmetries and mechanical desymmetrization.

**Next test**

Compare Milnor invariants of spatial handcuff chains, indexed component symmetries and mechanical desymmetrization.

## L04

### A signal need not track the topological hand

**Catalogue claim**

Linked-ring computations give opposite circular-dichroism signals without changing the indicated hand. Relaxed conformers are a control. This concerns a proposed observable, not an invariant theorem.

Evidence in snapshot · Finite evidence

[alkene-link-ecd.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-link-ecd.md) · [alkene-link-ecd-minima.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-link-ecd-minima.md)

**Assessment** Computational control. The general conformational sensitivity has direct precedent.

[The γ-lactone study, fig. 6](https://arabjchem.org/electronic-circular-dichroism-prediction-on-monomeric-and-dimeric-lactone-derivatives-an-important-role-of-conformational-averaging/) explicitly compares opposite calculated Cotton effects for two conformers. [The 2018 diarylcarbinol study](https://www.mdpi.com/1420-3049/23/1/128) explains the risks of extrapolating a spectral sign between related compounds.

The [unrestrained C₆₄H₁₂₄ pair](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-link-ecd-minima.md) is a matched control. Both calculated minima have the same alkene-oriented linking number −1. A certified skeleton motion preserves the matching. The sign of the first bright transition in the selected electronic model differs. This defeats that individual proxy within the model and gives no general conclusion about an experimentally averaged spectrum. Check state tracking, higher-level electronic calculations and conformer populations before experimental extrapolation.

**Next test**

Check state tracking, higher-level electronic calculations and conformer populations before experimental extrapolation.

## L05

### One shared parity for any circuit length

**Catalogue claim**

Two equivalent chains between successive alkenes give exactly two switching classes. Forgetting a single frame permits both. Isotope reading needs corrections if priority changes along a chain.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[alkene-circuit-parity.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-circuit-parity.md) · [betweenanene-bridge-stereochemistry.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/betweenanene-bridge-stereochemistry.md)

**Assessment** Established graph theorem with a candidate chemical decoder.

[Sozański and Zaslavsky, as stated in Proposition 4.1](https://people.math.binghamton.edu/zaslav/Tpapers/petersen.pdf#page=8) classify signatures by circle products. One cycle has one bit. Either choice at a single unspecified edge changes it. [Marshall and Lewellyn, footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) already isolated the single-alkene example and identified the equal-bridge naming issue. [IUPAC's betweenanene entry](https://goldbook.iupac.org/terms/view/B00638) records the trans disposition. [McMurry et al.](https://doi.org/10.1021/ja00271a023) provide a structural precedent with multiple alkenes.

The [molecular identification](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-circuit-parity.md) makes an exchange of partner paths into an actual carbon automorphism. One interior isotope per pair suffices to select that path at both ends, and any unmarked pair can still switch under the stipulated isotope-only test. With general unequal isotope words the ends may disagree. Add the number of such disagreements to the number of E frames modulo two. This explains a Z,Z,Z one-circuit example. Both the graph and the comparison hypotheses matter. Search cyclopolyalkenes and betweenanene stereochemical encodings for the end-change correction.

**Next test**

Search cyclopolyalkenes and betweenanene stereochemical encodings for the end-change correction.

## L06

### Paired networks with fixed endpoints

**Catalogue claim**

For connected paired networks use cycle signs and paths between anchors. The theta cage has four outcomes with fixed hands and 40 allowing all hands. Two suitable isotope marks make all three spoke readings accessible.

Evidence in snapshot · Lean component + Written argument + Finite evidence

[alkene-network-switching.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-network-switching.md)

**Assessment** Direct reduction to signed switching. Cage counts and the tracer reader are applications.

For p≥1 fixed vertices, add a hub with one fixed positive edge to each anchor. Apply [Zaslavsky, Propositions 4.1–4.2](https://people.math.binghamton.edu/zaslav/Tpapers/petersen.pdf#page=8) to the enlarged graph. A switch preserving these added signs has the same value at the hub and at every anchor. Global negation sets all of these to +1. Conversely every allowed switch extends. The additional cycle products are precisely the path products between anchors. The ordinary connected cycle rank is now (E+p)−(V+1)+1=E−V+p. With no anchors it is E−V+1. Thus the anchored version follows from the ordinary theorem, even with parallel edges.

The [three-spoke cage](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/alkene-network-switching.md) requires identifying which bridgehead swaps preserve the chosen hands. Equal hands within each pair give four frame orbits for distinguishable spokes. Over all hands the group fixes 128, 0, 0 and 32 complete assignments respectively, giving 40. Distinguishing one hub on each side by isotope makes all three spokes readable in the stated construction. Edge permutations can reduce the count on other graphs. Compare tracer recovery against symmetric spokes and all allowed local-hand stabilizers.

**Next test**

Compare tracer recovery against symmetric spokes and all allowed local-hand stabilizers.

## L07

### When two partial records forbid one another

**Catalogue claim**

Two theta-cage observations each permit 20 of the 40 configurations with empty intersection. Ordinary conversion can merge them. The repair preserved all 621 tested observations using the original identifier.

Evidence in snapshot · Lean component + Finite evidence

[partial-ring-stereochemistry.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/partial-ring-stereochemistry.md)

**Assessment** Strong candidate software witness. Conversion losses and unspecified alkene information have prior reports.

[O’Boyle, ChEMBL duplicate analysis and fig. 6](https://link.springer.com/article/10.1186/1758-2946-4-22) already reports disparate InChIs and SMILES collisions, including an unknown versus cis ring double bond in Open Babel. [RDKit's book](https://www.rdkit.org/docs/RDKit_Book.html#stereochemistry) describes the two perception algorithms. Equality of a full identifier and equality of the implied completion sets are distinct tests.

For the [theta records](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/partial-ring-stereochemistry.md), we independently enumerated the 3⁷ words with one unspecified value per site. At each left or right hub pair exchange, swap its two hand entries and complement each specified spoke. Minimizing over the four resulting words gives 621 observation orbits. Expanding unspecified entries and minimizing the complete words gives 40 complete orbits and **540 distinct completion sets**. With all hands and A open, equal and opposite B,C readings each allow 20 and have empty intersection. This check uses only the group action. The pinned RDKit 2025.09.6 and InChI 1.07.3 replay reports 504 unchanged newer-mode records, 81 changed identifiers with unchanged sets and 36 strict enlargements. It preserves all 40 complete cases. Recovery of 621 uses the retained full InChI. A lossy SMILES alone cannot distinguish the two originals. Repeat on current versions and document exactly where each identifier changes.

**Next test**

Repeat on current versions and document exactly where each identifier changes.

## L08

### Exact hydrogen cost of directional SMILES

**Catalogue claim**

In the alternating CH and two-coordinate N model, even cis count needs no explicit H. Odd needs exactly two on a CH–CH single bond. Without a suitable bond the requested directional pattern is impossible.

Evidence in snapshot · Lean component + Written argument

[cyclic-directional-smiles.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/cyclic-directional-smiles.md)

**Assessment** Narrow candidate sharpening of a documented conflict.

[OpenSMILES, Atom-based Double Bond Configuration](https://opensmiles.org/opensmiles.pdf#page=26) already explains the closure conflict in cyclooctatetraene and suggests explicit hydrogen. The [project statement](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/cyclic-directional-smiles.md) fixes an unsubstituted Kekulé cycle with alternating single and double bonds. Each atom is CH or two-coordinate N with no H. Each double bond must be represented by ordinary directional single bonds.

Each cis continuation toggles one binary direction. An even number allows closure without explicit H. An odd number requires leaving a ring single bond undirected. Both adjoining double bonds lose a marker at that end, so the two endpoints must both be CH and must both provide an explicit directional H bond. Conversely cut there and propagate directions around the remaining path. This yields the sharp 0, 2 or impossible classification. Aromatic rewrites, altered constitutions, extended syntax and implied frames are excluded. Compare SMILES writer algorithms for minimal directional-marker placement on conjugated rings.

**Next test**

Compare SMILES writer algorithms for minimal directional-marker placement on conjugated rings.
