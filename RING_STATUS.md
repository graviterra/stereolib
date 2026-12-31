# Ring research and proof status

The public tetrahedral evaluator has a recursive source characterization. Independent chemical correctness for every ring in the intended domain remains open. This page records the domains, molecular witnesses and verification history. [Project overview](README.md) · [Evaluator and replay guide](docs/ring-evaluator.md)

[Research notes by question](docs/research-notes/) · [Reproduce the population examples](docs/research-notes/ring-populations.md)

[**Draft manuscripts and verification data**](docs/manuscript/) connect the short six-site classification to the integrated treatment. Their geometric assumptions, numerical replays and proof boundaries are recorded by edition. The independent chemical completeness question remains open.

## Which symmetries can survive a change of shape?

For every finite bond graph, the [joint-record theorem](TetraStereo/Combinatorics/UniversalRingNetworkSensorJoint.lean#L174) characterizes all attainable groups of the observed pair readings when the complete distance table loses every nonidentity graph symmetry. A [separate component test](TetraStereo/Combinatorics/UniversalRingNetworkSensorSurvival.lean#L37) allows a general observation predicate. Each test uses real injective placements with every bond length fixed. Experimental accessibility and an effective procedure for arbitrary observations remain open.

[Find the proofs, hydroquinone example and replay](docs/research-notes/README.md#measurements-and-reconstruction)

## What exact geometry can recover

The [eighteen geometry studies](docs/research-notes/geometry/) give reproducible tests for shared coordinates, continuous motion, distances, atom correspondence and design. The first ten added 759 Lean modules. Eight more add 432. The eighteen proof entry points contain 1,088 kernel-authority assertions, including repeated references. This counts checks in the archived sources. It does not count distinct discoveries.

- [Every triangle can agree](docs/research-notes/geometry/modes/ring-triangles.md) in two ideal ring geometries even when only one is chiral. The computation pools the three side lengths of each triangle and discards its atom labels.
- [One missed length](docs/research-notes/geometry/guard/) can defeat an entire rational sweep of a prescribed interval. The counterexample requires a strict local angle test in the specified geometric model.
- [Six sites](docs/research-notes/geometry/choice/) give a distance forced by the dimension. If each measured squared distance is within ε of its target, any fixed factor greater than 11 bounds the missing square’s error in units of ε on a sufficiently small interval. The factor 11 has no such interval.
- [A 72-carbon ring](docs/research-notes/geometry/path/) shows how individually unique local matches can be incompatible. [Counting best assignments](docs/research-notes/geometry/gauge/) gives an exact four-query identification procedure for the specified reflection classes. The geometric premises and finite search have separate arithmetic replays.
- [The strip example](docs/research-notes/geometry/cages/) includes formal counts and a [separate executable regression file](TetraStereo/Combinatorics/HexagonCageReplay.lean). Archived build logs retain the cache warnings. Clean compilation against pristine dependencies remains a separate check.

The questions are about specified geometric models. Selecting a faithful chemical model, proving IUPAC coverage and validating experimental stability each require further evidence.

## When five turns cannot coexist

In a strip of overlapping six-rings, two parallel rails are connected by two-bond rungs. A turn sign records the orientation of the previous rail atom, the next rail atom and the rung centre at a rail site. The signs depend on that order. They are independent of CIP priority.

[Try the 21-carbon example](https://www.graviterra.org/stereolib#sl-turns). The five interior signs **− + + + −** force the two rung centres X₁ and X₅ to coincide. Each four-sign restriction extends to an embedding on the same graph. The [Lean proof](TetraStereo/Combinatorics/HexagonStripThreshold.lean) treats the spatial impossibility and each release. The [finite count](TetraStereo/Combinatorics/HexagonEnumeration.lean) accepts 88 of 128 planar candidates including the two end choices. The [note](docs/research-notes/cages-note.pdf) supplies the connection to spatial placements.

For strips with at least five rail steps, fix unit carbon bonds and ideal tetrahedral angles. Require distance at least r for **every** nonbonded carbon pair, including those two bonds apart. The test inputs are only the indexed turns on one rail.

| Inclusive minimum r, in bond lengths | Consequence |
| --- | --- |
| 0 ≤ r ≤ 1 | For every k there is an impossible assignment whose restrictions to any k or fewer sites all extend on the same strip. |
| 1 < r ≤ √(8/3) | Exactly eight words occur at each length. Interior turns alternate and the two ends are free. Pair tests suffice. |
| r > √(8/3) | No placement exists. Each rung already puts its two ends at distance √(8/3). |

For a strict lower bound, equality at either threshold belongs to the next row. The [clearance theorem](TetraStereo/Combinatorics/HexagonClearance.lean) includes attainment. The [perturbation result](TetraStereo/Combinatorics/HexagonStability.lean) permits errors up to (12L²)⁻² in squared bond lengths and local bond dot products for the constructed L-step strips with nonbonded minimum 4/5. This tolerance shrinks with length. A method passing additional state between tests can escape the restriction on tests of k signs.

[23 checked conclusions](TetraStereo/Combinatorics/HexagonResults.lean) · [Source hashes](docs/papers/data/ring-theorems/checks/lean-sources.sha256) · [Focused build log](docs/papers/data/ring-theorems/checks/lean-build.log) · [Python solver](tools/hexagon_cages.py) · [Eight coordinate examples](docs/papers/data/ring-theorems/chemistry/cages.sdf) · [Replay package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-theorems.zip)

The entry point repeats selected kernel checks. Its dependency plan has 45 project modules including the check command. The recorded build reused cached packages with local changes. A clean rebuild against pristine dependencies remains untested. The general reconstruction algorithm and hydrogen-contact model have written arguments and finite controls outside that entry point. The chosen cutoffs do not establish physical stability.

## Three bridges sharing two caps

A [fixed synthetic projection](docs/research-notes/overlap-note.pdf) of C₆₈H₁₀₂ has eight alkene sites. Give all eight the letter E. Each pair of paths between the caps admits a three-dimensional lift. The required absolute depth differences are 0.00 Å for AB, 5.12 Å for AC and 5.20 Å for BC. One pair of caps cannot satisfy all three requirements. The [joint calculation](docs/papers/data/ring-overlap/reports/molecule.json) admits 16 words across 1,440 signed lifts from 65,536 trials. Separate cycle tests admit a seventeenth word. Every complete lift has Z at site 8.

[Rotate the paths](https://www.graviterra.org/stereolib#sl-bridges) · [Structure records](docs/papers/data/ring-overlap/chemistry/lifts.sdf) · [Run the solver](tools/ring_overlap.py) · [RDKit replay](validation/ring-chronology/check_ring_overlap_molecule.py) · [Pascal and colleagues’ coordinate controls](docs/papers/pascal-bridges.md)

This is a written proof in a projection model with computational controls. The controls distinguish crystal, calculated and synthetic coordinates. The tetrahedral strip and projected alkene experiments use different geometric constraints.

## One decoder and many lattice groups

For the [bipartite sign factor](docs/research-notes/seam-note.pdf), h is a power of two at least four. The component selections containing even totals on each side form a binary vector space. Under the note’s hypotheses this space gives the entire quotient of integer points in the real sign span by the lattice of half-differences of rows. Its dimension is the difference between real and binary rank, at most **⌊(2h − 3)/5⌋**. At h = 64 the 101-edge example forces gap 25.

The [endpoint construction](docs/research-notes/one-decoder.pdf) uses 125 edges at h = 64, the smallest common size admitting all gaps from 1 to 25. Permute 25 right endpoints with zero decoder label. Each cycle, including a fixed point, contributes one bit of lattice class. [One swap](https://www.graviterra.org/stereolib#sl-swap) splits one cycle or joins two and doubles or halves the number of classes. The vertex selected for each input stays fixed. Individual sign rows may change. The [integer replay](docs/papers/data/one-decoder/verify.py) checks 2,336 cases, including one permutation of every cycle type at h = 64.

Even the number of classes can miss another distinction. With 19 cycles all these systems have **524,288 classes**, yet the [minimum number of hidden signs](docs/research-notes/centers-note.pdf) needed to represent masks annihilating the fixed space can be 0, 1, 2 or 3. The fixed space itself requires only equalities.

[With unobserved arms](docs/research-notes/mate-note.pdf), any finite collection of finite abelian quotient groups can share the same observed signs. The [fully paired four-port question](docs/research-notes/mate-note.pdf) remains open. A common binary complement does not supply real equations realizing an appropriate opposite system. The [seven Lean checks](TetraStereo/Combinatorics/ContactFactorSeam.lean) cover additive coverage lemmas. The graph construction and arithmetic classifications use written proofs.

## Empty lattice simplices in dimension nine

An empty lattice simplex contains no lattice points besides its vertices. Which groups can be left over when one divides the ambient lattice in its span by the lattice generated by its edge differences? The [dimension-nine argument](docs/research-notes/sixth-note.pdf) gives precisely the finite abelian groups generated by at most five elements, even if one requires only the five-dimensional faces to be empty.

The proof combines a reduction to zero sums, an external classification of empty four-dimensional simplices, finite enumeration and symbolic arguments beyond the search range. The [C search](validation/ring-chronology/prism_nines.c), [independent checks](validation/ring-chronology/check_ring_prism_search.py) and [reports](docs/papers/data/sixth/reports/) cover the computational part. A fresh serial replay matched all 80 odd primes from 3 through 419, the two exceptional lists at 19 and 31, and the summary byte for byte. The result is computer-assisted and has no Lean certificate. See the [residue reduction](docs/research-notes/reslift-note.pdf), [other dimensions](docs/research-notes/nine-note.pdf) and [mathematical review](docs/research-notes/mathematics.md) for hypotheses and priority questions.

## When prediction forces a cycle

A lamp records whether the two signs at a site disagree. The fully paired model includes **all** sign solutions of a homogeneous real linear system. Every sign belongs to one observed pair. Each word with an even number of lit lamps occurs once up to reversal and no odd word occurs. Orient the rows using one solution and encode negative signs as bits. With both orientations included, the binary rank minus the number of sites counts the hidden dimensions.

To predict a full row, fix one sign positive. An affine prediction computes each remaining bit as a parity of chosen reading bits, possibly flipped by a constant. Agreement counts **whole rows** across the uniform list of possible readings. It is not the fraction of individual bits guessed correctly.

| Hypothesis | Consequence at any length |
| --- | --- |
| At most four hidden bits and agreement on one affine hyperplane of readings | [A cycle is forced](docs/research-notes/halfcover-note.pdf). The size of a set of correct readings alone does not establish the hyperplane hypothesis. |
| At most four hidden bits and agreement strictly above 9/16 | [The cycle and perfect prediction follow](docs/research-notes/sixcircuit-note.pdf). |
| Five or six hidden bits and imperfect agreement strictly above 9/16 | A correct affine half is necessary. In the resulting two-cycle description the [odd cycle stays fixed](docs/research-notes/phasecover-note.pdf) across maximal ordinary split sets. Existence of such a noncycle remains open. |

In the [more general setting with unique corrections](docs/research-notes/tennext-note.pdf), the only rates strictly above 9/16 are 5/8, 3/4 and 1. The six-point failure pattern at 5/8 would require at least seven hidden bits under full pairing. Neither its existence at seven nor sharpness at 9/16 in the paired model follows.

**A related theorem about subset sums.** Draw every directed edge whose increase in total weight is a fixed nonzero step. Let r be the binary rank of the masks of changed coordinates. Suppose repeated scores touch no edge. There is no restriction on how many times an isolated score can occur. If a path reaches 2ʳ vertices, [every move is a binary carry on blocks](docs/research-notes/monophase-note.pdf). The [three-bit calculation](docs/papers/data/monophase/reports/counter.json) checks 5,040 orders. Within any nontrivial component, its path attains the bound for its own rank exactly when the masks are nested by inclusion. The [replay](validation/ring-chronology/check_ring_marker_graph.py) checks 16,450 components and 22,612 nested stretches. The general proof uses a variance argument and a separate analysis of ties.

The distinction matters even in four positions. With weights 3/2, 5/2, 7/2 and −1/2 the even subsets have scores 0 through 7, each unique in the whole cube. But the score 7/2 occurs twice on the odd side and touches a unit step. Looking just at the integer progression misses that tie. The note classifies the exceptional grouped weights when ties are allowed away from the chosen path.

## How many rows certify one class?

Let Γ be generated by the half-differences of sign rows. Let L be the integer points in their real span. For a nonzero class in L/Γ whose double is zero, length counts the fewest solution rows in an even representative. Three hidden bits give a sharp distinction.

* **Fully paired.** Every such class has minimum length six, regardless of the rank gap. This is conditional. The existence of a positive gap in this model remains open.
* **Extra signs allowed.** With a linear observation and unique corrections, minima six and eight are possible. In one system, fourteen classes need six rows and one needs eight.
* **Only the binary relations imposed.** A [code construction](docs/research-notes/individual-note.pdf) admits a ten-row minimum. The [slice argument](docs/research-notes/fibers-note.pdf), [geometric restrictions](docs/research-notes/tennext-note.pdf) and [full sign calculation](docs/research-notes/rankseven-note.pdf) explain why imposing all real sign solutions matters.

The [matched comparison](docs/papers/matched-sign-probes.md) uses two 64-sign systems with only ten observed signs. Both have 32 oriented solutions, binary rank 8 and identical joint patterns at those ten positions. Their real ranks are 12 and 8. Their quotients have 16 elements and one element respectively. The [placement test](validation/ring-chronology/check_ring_matched_probes.py) checks 26,289 choices of one to three extra positions. The model fixes the coordinate correspondence.

## What happens inside a path?

The first denominator test asks for a linear form with every coefficient odd that vanishes on all sign solutions modulo eight. In a path forest passing this test, the [number of internal signs resisting independent reversal](docs/research-notes/spectrum-note.pdf) is at most 2^(t−1) − 2 for t ≥ 2 hidden bits. At three bits the proof reduces this to one. [Endpoint reciprocity](docs/research-notes/singleton-note.pdf) and [finite path bounds](docs/research-notes/influence-note.pdf) restrict the remaining cases.

**Through three hidden bits, passing the test forces every shared sign to reverse independently.** [Splicing out the free signs](docs/research-notes/collapse-note.pdf) preserves the rank gap and the parity question at each denominator. The proof does not show that every system passes the test or that the endpoint problem always preserves parity.

### Formal scope for these results

The following ten modules have 89 recorded kernel-only checks. The source and compiled-file hashes were checked against the focused build records. Each record combines the abbreviated build log and available checksums. The larger results also rely on written proofs and finite computations. The checks do not certify all of those arguments or a translation to chemical nomenclature.

| Lean module | Checks | Evidence |
| --- | ---: | --- |
| [ContactEndpointReciprocity](TetraStereo/Combinatorics/ContactEndpointReciprocity.lean) | 14 | [Build record](docs/papers/data/reciprocity/checks/ContactEndpointReciprocity-verified.txt) · [Note](docs/research-notes/singleton-note.pdf) |
| [ContactCutResponse](TetraStereo/Combinatorics/ContactCutResponse.lean) | 13 | [Build record](docs/papers/data/influence/checks/ContactCutResponse-verified.txt) · [Note](docs/research-notes/influence-note.pdf) |
| [ContactSignSplice](TetraStereo/Combinatorics/ContactSignSplice.lean) | 9 | [Build record](docs/papers/data/collapse/checks/ContactSignSplice-verified.txt) · [Note](docs/research-notes/collapse-note.pdf) |
| [ContactPuncturedProduct](TetraStereo/Combinatorics/ContactPuncturedProduct.lean) | 12 | [Build record](docs/papers/data/individual/checks/ContactPuncturedProduct-verified.txt) · [Note](docs/research-notes/individual-note.pdf) |
| [ContactIsolatedCharacter](TetraStereo/Combinatorics/ContactIsolatedCharacter.lean) | 8 | [Build record](docs/papers/data/fibers/checks/ContactIsolatedCharacter-verified.txt) · [Note](docs/research-notes/fibers-note.pdf) |
| [ContactPairSpectrum](TetraStereo/Combinatorics/ContactPairSpectrum.lean) | 10 | [Build record](docs/papers/data/rankseven/checks/ContactPairSpectrum-verified.txt) · [Note](docs/research-notes/rankseven-note.pdf) |
| [ContactCellDiameter](TetraStereo/Combinatorics/ContactCellDiameter.lean) | 4 | [Build record](docs/papers/data/halfcover/checks/ContactCellDiameter-verified.txt) · [Note](docs/research-notes/halfcover-note.pdf) |
| [ContactCircuitRank](TetraStereo/Combinatorics/ContactCircuitRank.lean) | 4 | [Build record](docs/papers/data/sixcircuit/checks/ContactCircuitRank-verified.txt) · [Note](docs/research-notes/sixcircuit-note.pdf) |
| [ContactPhaseExchange](TetraStereo/Combinatorics/ContactPhaseExchange.lean) | 5 | [Build record](docs/papers/data/phasecover/checks/ContactPhaseExchange-verified.txt) · [Note](docs/research-notes/phasecover-note.pdf) |
| [ContactMarkerGraph](TetraStereo/Combinatorics/ContactMarkerGraph.lean) | 10 | [Build record](docs/papers/data/monophase/checks/ContactMarkerGraph-verified.txt) · [Note](docs/research-notes/monophase-note.pdf) |

## When three sites share a sign

[Research note](docs/research-notes/port-note.pdf) · [Standalone package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-sign.zip) · [Certificate tool](tools/ring_branch_parity.py) · [Tables and search results](docs/papers/data/full-sign/reports/)

Choose one signing for every even word and include its opposite. Suppose one arm at each of three distinct sites always has the same sign, allowing fixed sign switches. Then the real span of the signings contains an **integer vector with odd sum**. Twice this vector belongs to the lattice generated by sign half-differences. The result concerns linear combinations. It does not require an odd reading in the original table.

The [certificate procedure](validation/ring-chronology/check_ring_branch_parity.py) asks for at most **4(t+1)** signings, where t is the binary difference rank minus the number of sites. It does not need t as input. On the 70-site abstract example the procedure uses 272 distinct queries. A separate [three-site classification](docs/papers/three-sign-tables.md) counts all sign points in each of the 256 spans. Only 32 spans recover exactly the proposed table.

### What remains under full observation

Require the signings to be exactly the sign solutions of homogeneous real equations, with all arms paired, every even reading represented once up to reversal and no odd readings. Merge signs equal up to a fixed switch and draw each observed pair as an edge. A branch here means a shared sign at three or more sites. It does not describe the connectivity of a molecule.

* Through binary excess three, if any counterexample exists, one of minimum size has a merged graph made of **paths**. The descent preserves an upper bound on length. It does not exclude larger branching failures.
* At arbitrary excess the question reduces to two tests. Do all such unions of paths preserve integer parity? Can a four-sign system satisfying the singleton condition exist? In this second test four individual signs and the products on the remaining pairs must give exactly one assignment when the two total products match and none otherwise. Every even mask supported on the four individual signs must lie in the binary difference span. This condition requires excess at least four. Both tests remain open.

[ContactBranchParity](TetraStereo/Combinatorics/ContactBranchParity.lean) has [ten recorded kernel checks](docs/papers/data/full-sign/checks/branch-verified.txt). They cover the obstruction to an all-odd equation modulo eight and its exact-equation corollary. The certificate bound and structural reduction use written proofs. The [triangle search](validation/ring-chronology/check_ring_port_triangles.py) and [matching search](validation/ring-chronology/check_ring_port_matchings.py) supply finite steps. The last exclusions use the argument in Section 9. Chemical realization remains a separate problem.

## When every piece passes

[Research note](docs/research-notes/join-note.pdf) · [Four replays and proof sources](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/join-parity.zip) · [Integer reduction](validation/ring-chronology/check_ring_join_group.py) · [Results](docs/papers/data/join-parity/reports/)

A site reads 1 if its two signs differ. The question concerns the **integer points of the real span** of the sign rows. Does every such point have even coordinate sum? A join matches two signs shared by neighbouring pieces, then removes the shared coordinates. An integral result can require fractional values in the coordinates that were removed.

### The same observations, two different answers

In the depth-four example there are ten observed pairs and additional unobserved arms. Both systems give every even ten-bit word once up to global reversal. A change in the signs at one observed pair leaves its disagreement bit unchanged on every row.

| Measurement | Original pair | Changed pair |
| --- | ---: | ---: |
| Even words / oriented signings | 512 / 1,024 | 512 / 1,024 |
| Real rank / binary difference rank | 62 / 61 | 62 / 61 |
| Integer points modulo the lattice of sign half-differences | ℤ/16ℤ | ℤ/16ℤ |
| Distinguished element in the dual group | 0 | 8 |
| An integer point with odd sum | Impossible | Possible, with shared denominator 16 |

Here is how the test works when every piece passes locally. Restrict the integer equations of each piece to the coordinates it shares with neighbours. Sum the resulting lattices in common edge coordinates to form `K`. Choose one equation with all coefficients odd at each vertex. The sum `b` of their restrictions is even because every shared sign is counted twice. Changing the choices alters `b/2` by an element of `K`. The class **θ = [b/2]** belongs to the torsion subgroup of the quotient by `K`. It vanishes exactly when the joined system preserves parity. For nonzero θ, the least denominator depth is one plus the largest s for which θ is divisible by 2ˢ in this finite group.

For the table above, a basis for `K` is **(1, 15), (0, 16)**. Add the two coordinates modulo 16 to read a class. Section 4 gives the local coefficient sums modulo 32 as 0 and 16 for the two choices. Adding two unchanged restrictions and halving gives 0 modulo 16. Changing one gives 8. Changing both gives 0 again. The [raw row calculation](docs/papers/data/join-parity/reports/group.json) computes the character on a generator independently. Section 3 explains why the two groups in this example are dual and how local indices enter in general.

With hidden arms the [construction](tools/ring_join_depth.py) works on **every finite tree with at least one edge** and every positive depth. An odd number of changed vertices causes failure only on the complete tree. Every proper connected subtree still passes when exposed markers count as exterior arms. These are written theorems. The [tree test](tools/ring_tree_parity.py) and [two-piece test](tools/ring_join_parity.py) have finite replays covering five trees, their 64 nonempty proper connected subtrees, ten selected depths through 16 and 360 seeded joins. No extra sign solution or molecular geometry follows from the odd integer point.

### What full observation changes

Here every arm belongs to an observed pair. The sign solutions of a common homogeneous linear system must give each even word exactly once up to reversal and no odd words. The **binary excess** is the binary difference rank minus the number of sites. A rank gap means the real rank is larger than the binary rank.

* [Two bits across a ring cut](docs/research-notes/two-bit-note.pdf) finds every parity cut from the full sign table. Under uniform sampling the two sides share at least two bits of information. At equality each side’s readings determine its signs up to reversal. The [factorization tool](tools/ring_parity_cuts.py) recovers a tree of pieces. Three fourteen-site wirings were [checked on all 8,191 cuts each](docs/papers/data/mixed-closure/reports/parity-cuts.json).
* At excess three, if the binary span of differences contains the reversal of the two marked arms alone, the real span contains a vector with **zero on those two arms and signs everywhere else**. Two such sides cannot make a genuine parity cut. Through **parent excess four**, joining two children without a rank gap cannot create a gap. After suppressing freely reversible shared pairs, a cut with at least two sites on each side needs **at least thirteen sites**. Attainment at thirteen remains open. The sixteen-site bound needs the additional partner hypotheses of Section 7.
* [Six-row failures](docs/research-notes/paired-note.pdf) and [the mixed-product argument](docs/research-notes/mixed-note.pdf) constrain a possible rank gap at excess three to **11–115 sites** after suppression, or **11–92** if the specified redrawing that preserves degree parity is allowed. A rank gap alone does not prove a parity failure. [Six-row computations](docs/papers/data/paired-sextet/reports/) · [Mixed-product computations](docs/papers/data/mixed-closure/reports/)

**Open question.** At a genuine cut with all arms observed and locally passing pieces, can θ be nonzero? An irreducible system without a nontrivial cut needs a separate argument. The general tree and full-observation theorems are written arguments with finite checks. The local Lean statements below cover a narrower part of the six-row argument. Universal chemical correctness remains open.

## What seven sites can hide

[Mathematical guide](docs/research-notes/mathematics.md) · [Three-page note](docs/research-notes/columns-note.pdf) · [Interactive experiment and study package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seven-columns.zip)

A site compares its two arm signs. Over all solutions to either of the displayed scalar equations in the note, every even seven-bit report occurs twice, with opposite signings, and no odd report occurs. Both examples have binary difference rank 13, compared with seven for a cycle. No pair of arms is locked to a fixed ratio. The [through-six classification](docs/research-notes/unique-note.pdf) and these witnesses make seven the first exception for three or more sites. A and B are inequivalent even after switches and site permutation. Only B admits all sixteen sign assignments on every pair of sites.

The [measurement replay](validation/ring-chronology/check_seven_columns.py) compares **signed A and positive B on fixed slots**, counting opposite rows separately. A measurement reads both signs at one site. Each of the 256 rows has a certificate on four sites. The best fixed five distinguish only 250 answers. Sites 2–5 followed when needed by 6 or 7 suffice. A decision-tree recurrence excludes four adaptive questions. [Fixed counts and strategy](docs/papers/data/seven-columns/reports/seven-columns.json)

The [sensor placement theorem](docs/research-notes/probe-placement.md) lets the decoder see the lamp pattern in both cases. Switching the two signs together at sites 2, 5, 6 and 7 of B gives B′. For A and B′, choosing sites after seeing the lamps requires two, while a fixed installation requires all seven. This is the only relative switch with that gap among 64 choices modulo reversal. The [replay](validation/ring-chronology/check_seven_placement.py) also finds shortest certificates of size three for 84 rows and four for 172 in the original no-lamp experiment. These conclusions use finite enumeration and a written argument.

The [coordinate study](validation/ring-chronology/check_seven_sections.py) uses **positive A**. Switching its eight affected slots flips four report bits and preserves the even table. It changes the registration between the two equations. The 256-row calculation applies only to the signed convention above. A cycle and both positive equations give the same 64 indexed E/Z words in three ideal drawings of one 84-carbon ring. [Coordinates](docs/papers/data/seven-columns/examples/) · [RDKit 2025.09.6](docs/papers/data/seven-columns/reports/rdkit-2025.json) · [RDKit 2026.09.3](docs/papers/data/seven-columns/reports/rdkit-2026.json)

| Formal component | Kernel-only checks | What they cover |
| --- | ---: | --- |
| [ContactSeven](TetraStereo/Combinatorics/ContactSeven.lean) | 15 | Pinned and physical lifts for A, all 91 pair witnesses |
| [ContactSevenSecond](TetraStereo/Combinatorics/ContactSevenSecond.lean) | 10 | B and every two-site extension |
| [ContactSevenChain](TetraStereo/Combinatorics/ContactSevenChain.lean) | 23 | Switching, inverse chain codes, terminal reversal and derivative product |
| [ContactSixRows](TetraStereo/Combinatorics/ContactSixRows.lean) | 9 | Six-row halving and a sixteen-arm obstruction under even-weight hypotheses |
| [ContactSextetMatch](TetraStereo/Combinatorics/ContactSextetMatch.lean) | 10 | Exchanging and repartitioning pairs in a failing sextet and the resulting sign patterns in each cell. [Build record](docs/papers/data/paired-sextet/checks/matching-verified.txt) |
| [ContactSlices](TetraStereo/Combinatorics/ContactSlices.lean) | 5 | A nonzero function of degree at most d confined to a cube slice forces the defining affine form to use at most 2d coordinates |
| [ContactReplacement](TetraStereo/Combinatorics/ContactReplacement.lean) | 8 | Exact covers, substitution and zero-level orientations |
| [ContactArrows](TetraStereo/Combinatorics/ContactArrows.lean) | 7 | Conditional directed-graph bounds |

The [slice support theorem](https://arxiv.org/pdf/2310.13277#page=2) of Linial and Radhakrishnan implies the bound formalized in ContactSlices. Fix unused coordinates at a point of nonvanishing and apply their result to the remaining hyperplane.

[Seven-site build records](docs/papers/data/seven-columns/checks/) · [Replacement records](docs/papers/data/rigid-signs/checks/) · [Exact-cover argument](docs/research-notes/rigid-note.pdf) · [Replacement replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/rigid-signs.zip)

The lower bound of six sample rows in the note is a written argument about separating columns. The six-row Lean lemma above concerns a different integer-lattice obstruction. Both equations have odd coefficients, so neither loses parity on the integer span test. Whether unique lifts can lose the sole global parity when every arm is observed remains open. The [restricted census](validation/ring-chronology/check_seven_extensions.cpp) assumes a missing two-site pattern, which excludes B. The [unrestricted classification](docs/research-notes/seven-note.pdf) covers sign points of real homogeneous linear systems at seven paired sites, with a unique lift up to reversal for every even report and none for any odd report. Up to switches, site permutation and arm exchange, the three families are the cycle, A and B. This result leaves physical stability open.

The [census](validation/ring-chronology/check_seven_census.cpp) has 1,900 starting cases. Its [351 terminal outcomes](docs/papers/data/seven-columns/reports/census.txt) include two cycle outcomes, 229 for A and 120 for B. These counts include repetitions. Section 5 gives the reduction without a coefficient cutoff. The [standalone package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/cut-compression.zip) includes every range, the [product test](validation/ring-chronology/check_seven_products.py) and the underlying sources. Both classifications use written and computational arguments. Section 17 identifies the Lean results. Loss of integer parity in this fully observed model requires at least eight sites, and [through ten](docs/research-notes/paired-note.pdf) it requires binary excess at least four.

A stronger observation reveals the complete signing for a chosen even reading. [Section 13](docs/research-notes/seven-note.pdf) proves recovery in as many adaptive observations as the real dimension. At bounded binary excess the optimal expected number grows logarithmically in the number of sites. The [decoder](tools/ring_lift_recovery.py) assumes the model and uniqueness. Its [replay](validation/ring-chronology/check_ring_lift_recovery.py) includes three [4,096-site trials](docs/papers/data/seven-columns/reports/recovery.json) using 31, 105 and 106 observations. Computation time can still be exponential.

## Four reports and the hidden signs of rings

[Try all 32 outcomes](https://www.graviterra.org/stereolib#sl-quartets) · [Worked example and proof](docs/research-notes/quartets-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-quartets.zip)

In the [two eight-site drawings](docs/research-notes/direct-note.pdf), take four distinct reports with even E counts at each site. Normalize the first sign at site 1 to + in each realization. Mark sites with an odd number of negative first signs. Using second signs gives exactly the same marks because each E changes which sign we see.

| Observation | Drawing A | Drawing B |
| --- | ---: | ---: |
| Distinct sets of four reports with even E counts | 85,344 | 85,344 |
| Choices including compatible depth assignments | 85,344 | 212,391 |
| Possible markings | 1 | 32 |
| Markings among the 8,736 quartets with two E and two Z at every site | 1 | 31 |

On B the missing marking `01001111` forces agreement at site 1. Two independent counts group [the recorded assignments](docs/papers/data/direct-sections/examples/) by quartets and by disjoint pairs. A separate search gives all seven sets of seven reports that cover all 32 markings while allowing different compatible assignments at each trial. Checking 1,511,808 subsets of affine cubes recovers the same list. One quartet covers at most 24 markings, two cover at most 28, and three can cover all 32 using eight reports. With seven reports at least four quartets are necessary. [Checker](validation/ring-chronology/check_ring_quartets.py) · [Witnesses and counts](docs/papers/data/ring-quartets/reports/quartets.json)

### The question under unique depth assignments

[Four-point sums and the uniqueness of ring lifts](docs/research-notes/unique-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/unique-sections.zip)

Assume precisely the even E/Z words occur, each with a unique assignment of depth signs up to simultaneous reversal. Drawing B above allows multiple assignments. In the unique case an integer relaxation that loses parity would require a forest of at least seven trees after merging arms with identical signs, at least three extra independent binary dimensions and real span dimension at least `n+4`. The [integer search](validation/ring-chronology/check_unique_parity.py) through six sites finds only the signed cycle up to symmetry. Its [six-site case](docs/papers/data/unique-sections/reports/unique.json) covers 524,288 normalized matrices in 928 orbits and 493,457 search states. With all arms observed, the existence of a unique-lift system that loses this integer parity remains open.

[Sharp four-point bounds and the hidden signs of rings](docs/research-notes/limit-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/dillon-limit.zip)

For a binary map with `m` input bits and `k` output bits independent modulo affine functions, choose four inputs whose bitwise sum modulo two is zero. Repetition is allowed. How many different output sums must appear? Put `N = 1 + k + k(k−1)/2`. The written proof gives these exact minima for `k ≥ 5`.

| Number of input bits | Minimum | Five output bits | Ten output bits |
| --- | ---: | ---: | ---: |
| At least k + 1 | N | 16 | 56 |
| k | N + 1 | 17 | 57 |
| k − 1 | N + 5 | 21 | 61 |

The study also gives a finite reduction at each fixed binary excess. The bound is too large for practical enumeration. [Incidence check](validation/ring-chronology/check_vanishing_flats.py) · [Small dimensions](docs/papers/data/unique-sections/reports/flats.json) · [Range census](validation/ring-chronology/check_dillon_range.py) · [Counts by rank](docs/papers/data/dillon-limit/reports/range.json)

### How far from a cycle?

[The algebra of four-point sums and hidden signs in rings](docs/research-notes/algebra-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/algebra-rings.zip)

Use the direct sign model. Take all sign assignments that satisfy a common system of real homogeneous linear equations. Assume the allowed reports are exactly the even words and each has a unique signing up to global reversal. Switch one solution to all positive. Write each minus sign as a one and include global reversal when computing the binary rank. The excess is this rank minus the number of sites.

A cycle has excess zero. The note proves two necessary conditions for a different structure, each with its own hypothesis. The quadratic argument uses the classification through six sites. The affine-half argument is independent of that search.

| Additional assumption | Minimum excess required of a noncycle |
| --- | ---: |
| Each pinned sign bit is a polynomial of degree at most two in the readings | 6 |
| The pinned signings contain an affine space of half their size | 4 |

The quadratic argument rules out every noncycle through eight sites, including higher excess at those sizes. The [finite replay](validation/ring-chronology/check_defect_algebra.py) checks local ingredients including the eight-row Gram matrices. In the seven-site example a pinned arm has degree six.

These are conditional lower bounds. The [seven-site exceptions](#what-seven-sites-can-hide) are outside the quadratic hypothesis. For general binary maps the study also identifies the dependencies among the plane equations. A nonzero dependency requires at least 14 sums above the basic bound N. A nonzero product in the associated algebra requires at least 889 above it. Examples attain both thresholds separately. These are counts of binary sums.

| Lean module and build record | Kernel-only checks | Scope |
| --- | ---: | --- |
| [ContactFourPoint](TetraStereo/Combinatorics/ContactFourPoint.lean) · [record](docs/papers/data/unique-sections/checks/fourpoint-verified.txt) | 9 | Four-solution halving, the integer lattice and overlap identities |
| [ContactDillon](TetraStereo/Combinatorics/ContactDillon.lean) · [record](docs/papers/data/dillon-limit/checks/dillon-verified.txt) | 10 | Construction attaining the first bound, its full range, size and absence of affine components |
| [ContactWedge](TetraStereo/Combinatorics/ContactWedge.lean) · [record](docs/papers/data/algebra-rings/checks/defect-verified.txt) | 13 | Symmetry, multiplication and associativity under the stated spanning, defect and separation hypotheses |

[Algebra examples](validation/ring-chronology/check_defect_algebra.py) · [Independent calculations](docs/papers/data/algebra-rings/reports/defects.json). The 32 checks cover the local statements in the table. The general classifications are written proofs. The 32 markings on drawing B come from finite calculations, with no claim about experimental stability.

## Eight questions for 161 depth assignments

[Interactive demonstration](https://www.graviterra.org/stereolib#sl-readings) · [Two-page argument](docs/research-notes/readings-note.pdf) · [Eight-question replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/depth-readings.zip) · [Parity on the original ring](docs/research-notes/direct-note.pdf) · [Geometry replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-sections.zip)

Two indexed drawings of a 96-carbon ring have the same 128 E/Z reports. Every one has an even number of E letters across **all eight sites**. This condition determines the last letter from any seven. On the second drawing the integer parity test accepts the impossible report `EZEZZZZE` and every other odd report.

| Drawing | Depth patterns up to reversal | Reports with 1 / 2 / 3 patterns | Reports passing the integer test |
| --- | ---: | ---: | ---: |
| [First](docs/papers/data/direct-sections/reports/exact.json) | 128 | 128 / 0 / 0 | 128 |
| [Second](docs/papers/data/direct-sections/reports/full.json) | 161 | 97 / 29 / 2 | 256 |

[Coordinate replay](validation/ring-chronology/check_parity_projection.py) examines all 65,536 sign choices per drawing. RDKit 2025.09.6 and 2026.09.3 each read back all 289 coordinate records. [Model data](docs/papers/data/direct-sections/examples/) · [All reports](docs/papers/data/direct-sections/reports/)

For the second drawing, keep letters 1, 3, 4, 5, 6 and 8. Compare the first depth signs at sites 1 and 2, then at 1 and 4. These eight answers determine the entire depth pattern, counting overall reversal once. The [independent enumeration](validation/ring-chronology/check_depth_readings.py) finds [111 successful plans](docs/papers/data/depth-readings/summary.json) among 10,584 choices of six letters and two distinct first-arm comparisons. No seven binary questions can distinguish 161 patterns. Subdivision of site 8 extends this optimal plan to a specific family of sign systems at all lengths from eight onward. The replay checks that extension through 12 sites.

The written study proves that for disjoint blocks of length at least eight, any subspace of the block parity checks can survive the integer test without adding sites. It also gives existence results for overlapping checks and complementary reports. [Block compiler](tools/parity_ring_closure.py) · [Checks](validation/ring-chronology/check_parity_ring.py) · [Block examples](docs/papers/data/direct-sections/examples/blocks/)

| Lean module | Kernel-only checks | Scope |
| --- | ---: | --- |
| [ContactEight](TetraStereo/Combinatorics/ContactEight.lean) | 10 | Eight-coordinate kernel, 13 ternary points, odd integer witness and span |
| [ContactTurnParity](TetraStereo/Combinatorics/ContactTurnParity.lean) | 12 | Ten-coordinate construction and local sign products |

These [22 checks](docs/papers/data/direct-sections/checks/) cover local algebra. The classification arguments and the eight-question result use written proofs and finite calculations. The counts describe ideal depth assignments under fixed indexing. Stability and experimental measurement of the signs remain open.

## Which parity checks survive ring closure?

[Eight-site example](docs/research-notes/parity-test.md) · [Classification](docs/research-notes/full-note.pdf) · [Reproduction package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-shadow.zip)

The [two-drawing replay](validation/ring-chronology/check_full_shadow_projection.py) enumerates all 65,536 assignments in each projection. Each has the same 128 E/Z strings. The projected integer lattice gives 128 on [A](docs/papers/data/full-shadow/reports/exact.json) and 256 on [B](docs/papers/data/full-shadow/reports/full.json). RDKit 2025.09.6 and 2026.09.3 each reproduce 256 coordinate records. The separate seven-site Fano check uses sign equations alone.

The written classification allows extra sites whose letters are independent of all the others. A space of parity differences on the original sites is attainable exactly when it contains all actual differences and vanishes at constant sites. [Compiler](tools/free_ring_closure.py) · [Table and sign tests](validation/ring-chronology/check_free_closure.py) · [Radix checks](validation/ring-chronology/check_radix_shadow.py) · [Reports](docs/papers/data/full-shadow/reports/)

| Lean module | Kernel-only checks | Scope |
| --- | ---: | --- |
| [ContactProjection](TetraStereo/Combinatorics/ContactProjection.lean) | 6 | Independent partner signs and integer residues |
| [ContactRepeat](TetraStereo/Combinatorics/ContactRepeat.lean) | 6 | Sixteen solutions of the twelve-arm system and an integer right inverse at zero input |
| [ContactNormal](TetraStereo/Combinatorics/ContactNormal.lean) | 13 | Signed expansion, uniqueness and the parity criterion in equation (N1) |
| [ContactRadix](TetraStereo/Combinatorics/ContactRadix.lean) | 8 | Two-dimensional division, digit uniqueness and shared corrections |

The 33 checks cover local statements. The general classification, asymptotic estimates and the software calculations have separate evidence. [Build records](docs/papers/data/full-shadow/checks/)

## When parity forgets ring closure

[The 32-site study](docs/research-notes/entropy-note.pdf) compares two different ideal projections of the same 384-carbon ring. For each projection, take the real span of its **actual depth-sign solutions**, admit every integer point in that span, and add each pair modulo two. The two sets of actual readings agree. This relaxed test gives very different answers.

| Projection | Distinct E/Z reports | Reports passing the relaxed test | Extra reports |
| --- | ---: | ---: | ---: |
| [Character](docs/papers/data/direct-entropy/reports/clean.json) | 32 | 32 | 0 |
| [One-hot](docs/papers/data/direct-entropy/reports/large.json) | 32 | 8,192 | 8,160 |

The [synchronization replay](validation/ring-chronology/check_synchronized_projection.py) examines all 2,048 normalized candidates per drawing and checks the 256 translates of the 32 reports on the second. A [third projection](validation/ring-chronology/check_table_projection.py) has 39 reports. Each of RDKit 2025.09.6 and 2026.09.3 reads back all 103 coordinate witnesses. This is a test of ideal geometry with high precision. Physical accessibility remains open.

The [table compiler](tools/table_ring_closure.py) accepts explicit lists of desired reports. The [table tests](validation/ring-chronology/check_table_closure.py) include 2,618 exhaustive cases and 150 seeded nonaffine examples. An unsuccessful search cannot establish impossibility. [Saturation checks](validation/ring-chronology/check_shadow_closure.py) · [Finite coverage tests](validation/ring-chronology/check_ternary_threshold.py) · [Reports](docs/papers/data/direct-entropy/reports/)

| Lean module | Kernel-only checks | Scope |
| --- | ---: | --- |
| [ContactShadow](TetraStereo/Combinatorics/ContactShadow.lean) | 12 | Reduction of rational spaces, dimensions, normal equations and index divisibility |
| [ContactBranch](TetraStereo/Combinatorics/ContactBranch.lean) | 12 | Weighted selection, indicators and transition tables |
| [ContactSynchronize](TetraStereo/Combinatorics/ContactSynchronize.lean) | 11 | Sign routing, uniqueness, products and integer parity |

These 35 checks cover local steps. The quotient theorem, global constructions, probability estimates and coordinate calculations have separate evidence. [Build records](docs/papers/data/direct-entropy/checks/) · [Reproduction package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-entropy.zip)

## Two drawings and one flexible reading

[One flexible choice saves six readings](docs/research-notes/last-reading.md) compares two specified high-precision projections of the same 384-carbon ring. With shared numbering, exact readings and an unknown choice of drawing, a fixed set needs 16 sites to recover the indexed report. A plan with just one adaptive choice needs ten. These are sharp worst-case counts. The [Python checker](validation/ring-chronology/check_last_reading.py) verifies both signed equations, all 4,960 triples, all 766 distinct reports and every branch of the adaptive rule. The lower bounds are mathematical arguments. This comparison has no Lean certificate.

[What a second sign can encode](docs/research-notes/sparse-note.pdf) covers the 256-report construction and the difference restriction. Its twelve Lean modules contain 99 kernel-only checks. In particular [ContactCoverage](TetraStereo/Combinatorics/ContactCoverage.lean) supplies 13 checks, including the derivation of a defect when a rank-k target is covered but no k-dimensional covering subspace exists inside that space. The regularity characterization and analytic estimates use separate arguments. [Build record](docs/papers/data/sparse-frontier/checks/coverage-verified.txt)

[How complex must the hidden signs be?](docs/research-notes/walsh-note.pdf) gives the 512-report construction. Both [RDKit 2025.09.6](docs/papers/data/two-sign-extension/reports/paired.json) and [RDKit 2026.09.3](docs/papers/data/two-sign-extension/reports/paired2.json) read all 16,384 letters from 512 coordinate witnesses. The [compiler](tools/walsh_ring_closure.py) uses twelve Walsh frequencies on this example. The [small tests](validation/ring-chronology/check_walsh_closure.py) cover 706 plans and 4,239,760 sign patterns. The rank-seven simplex minimum uses the five size-19 representatives in [Davydov, Marcugini and Pambianco, Table 6](https://arxiv.org/pdf/1802.04214#page=20). The [triangle test](validation/ring-chronology/check_walsh_triangles.py) concerns an equation, with no coordinate export.

| Lean module | Kernel-only checks | Scope |
| --- | ---: | --- |
| [ContactChannels](TetraStereo/Combinatorics/ContactChannels.lean) | 11 | Four solutions under the even-reading and sign-product hypotheses |
| [ContactWalsh](TetraStereo/Combinatorics/ContactWalsh.lean) | 17 | Inversion, rephasing and pair outputs |
| [ContactWalshConverse](TetraStereo/Combinatorics/ContactWalshConverse.lean) | 10 | Scalar realization under the exact phase-image hypothesis |
| [ContactCollisions](TetraStereo/Combinatorics/ContactCollisions.lean) | 5 | Direction and tetrad counts, conditional simplex bound |
| [ContactEnergy](TetraStereo/Combinatorics/ContactEnergy.lean) | 12 | Support and energy bounds for polynomial phases |
| [ContactReconstruct](TetraStereo/Combinatorics/ContactReconstruct.lean) | 6 | Majority reconstruction and affine sampling |
| [ContactChord](TetraStereo/Combinatorics/ContactChord.lean) | 6 | Path parity and its converse under simultaneous signed-sum coverage |

The [chord test](validation/ring-chronology/check_walsh_chords.py) joins a ten-edge path with 45 extra edges. Each added reading follows from the path between its endpoints. The signed equation accepts [524,800 of 1,048,576 pairs](docs/papers/data/two-sign-extension/reports/chords.json) of cuts and binary checks. The [512 examples](docs/papers/data/two-sign-extension/examples/chords/) use the alternating check. The general extension theorem in the note shows how to add O(n log n) determined readings at any rank without adding independent bits.

The seven modules supply 67 checks. The minimization argument, matching procedure, asymptotic bounds, geometry and external classification have separate evidence. [Build records](docs/papers/data/two-sign-extension/checks/) · [Standalone packages](docs/research-notes/packages/)

## Consecutive readings on a 32-site projection

The [32-site study](docs/research-notes/ring-windows.md) checks the 256 reported words against the signed integer equation. Extracting 24 independent parity checks bounds the number from above. The supplied signs attain the bound. Python tests all 1,024 consecutive stretches, giving exact lengths with up to three substitutions. Both RDKit releases recover all 8,192 letters from the deposited 3D models.

Eight related [Lean modules](docs/research-notes/ring-windows.md#what-lean-checks) contain 55 kernel-only checks. They cover graph cuts, support rigidity and construction results including reduction to one equation under the dictionary, pivot, disjointness and anchor hypotheses. The finite reading counts and geometry have separate evidence.

[ContactEleven](TetraStereo/Combinatorics/ContactEleven.lean) adds eight kernel-only checks for [two half-difference equations](docs/research-notes/second-sign.md). The seven-site equation allows 15 reports, the eleven-site equation 14. Each includes all eight requested reports. A separate direct enumeration checks a seven-site construction using both signs that admits exactly eight.

[ContactDefect](TetraStereo/Combinatorics/ContactDefect.lean) adds 14 kernel-only checks. Under the signed-lift hypotheses, a half-sum outside the binary code gives four distinct extra reports. The [seven-site example](docs/research-notes/second-sign.md#one-extra-report-can-force-three-more) gives all four.

[ContactPairs](TetraStereo/Combinatorics/ContactPairs.lean) adds nine kernel-only checks. For N target reports with the same defect, the extra reports must form at least 2N − 2 distinct unordered pairs. Eight targets require at least six extra reports. The [eleven-site example](docs/research-notes/second-sign.md#why-six-extra-reports-is-a-sharp-bound) attains six.

## Ring closure and error correction

A [23-site projection](docs/research-notes/ring-codes.md) admits exactly the 4,096 assignments of a binary Golay code. Every reported word has one allowed assignment within three changes. On the extended 24-site design, a report at distance four has six nearest assignments. The [reader](tools/ring_word_repair.py) returns every tie. Recovery assumes the right drawing and numbering and an appropriate error bound.

The [pairwise study](docs/research-notes/code-note.pdf) includes 59 kernel-only checks across seven modules. The [perfect-code study](docs/research-notes/flow-note.pdf) adds 64 across ten modules. See the [module list and proof scope](docs/research-notes/ring-codes.md#what-lean-verifies). The [repair replay](docs/papers/data/flow-closure/reports/repairs.json) covers 6,176 syndromes and 15,031 repairs. Both Golay tables were replayed in full from 3D coordinates. The 31-site Hamming example has 312 coordinate replays out of 67,108,864 assignments. The ideal geometry, required precision and interpretation of a transcription error are explicit hypotheses.

[How many sites does a parity rule need?](docs/research-notes/span-note.pdf) adds 49 kernel-only checks in ten modules. The written argument establishes a sufficient half-density condition on generator labels. The numerical checks recovered all 14,080 letters across the [256](docs/papers/data/affine-span/reports/feedback.json) and [128](docs/papers/data/affine-span/reports/virtual.json) allowed assignments in its two examples on each of two RDKit releases. The [four-site test](docs/research-notes/ring-codes.md#an-impossible-report) is a reproducible finite calculation. The general induction, external addition theorems, Fourier estimates and 3D readbacks have separate evidence.

## Ordinary distances and relative hands

[What a distance says about stereochemistry](docs/research-notes/atom-distances.md) studies two distinct problems. With a labelled projection, graph cuts determine which relative orientations agree between every pair of generic reconstructions. Without a projection, an exact distance can identify all the reflection choices on a path of rigid pieces under the shared-triangle hypotheses.

The [formal results](docs/research-notes/atom-distances.md#what-lean-verifies) include 87 kernel-only checks in ten modules. The [written proofs](docs/research-notes/atom-note.pdf) cover the geometric reductions and precision bounds. The [finite certificate](docs/papers/data/atom-distances/reports/spiro.json) separates 16,777,216 end-to-end readings for a synthetic thirteen-ring chain. It gives no minimum gap for that case. The [five glucan models](docs/papers/data/atom-distances/reports/turns.json) gave 275 single-site reversals in two RDKit releases.

In the [contact example](docs/papers/data/atom-distances/reports/contact.json), the best two fixed distances give 12 distinct answers on 16 retained shapes of a model cyclopentane. Choosing the second pair after the first reading distinguishes all 16. [CertificateCost](TetraStereo/Combinatorics/CertificateCost.lean) checks when a local certificate permits a strict expected saving for some positive integer prices, assuming a full-support distribution on a finite state space and the existence of a sufficient list. [ThresholdReads](TetraStereo/Combinatorics/ThresholdReads.lean) proves both sharp costs for the separate ordered model.

### Which sites must a fixed set of measurements cover?

[ContactMajority](TetraStereo/Combinatorics/ContactMajority.lean) and [ContactHull](TetraStereo/Combinatorics/ContactHull.lean) add 17 kernel-only checks for finite binary models. The first gives an exact observation criterion under pairwise constraints. The second determines every parity equation that holds across the surviving states. The [five-site example](docs/research-notes/atom-distances.md#why-must-a-fixed-plan-cover-all-five-sites) illustrates the distinction between cutting the state count in half and fixing a parity. These two modules are available directly in the repository, separately from the ten-module distance study.

### Choosing measurements on a chain of bridged rings

The [heavy-atom regression](validation/ring-chronology/check_diamond_threshold_chain.py) tests a labelled chain of twelve-membered rings on the diamond lattice. Each active site has two possible placements of chlorine and fluorine. At a 240 pm cutoff for atoms separated by at least three bonds, the only forbidden combination is a 1 immediately followed by a 0. The 27-site test therefore leaves 28 strings of zeros followed by ones, including the two constant strings.

For these 28 strings, **14 fixed distances or four adaptively chosen distances** suffice and both bounds are sharp. Each distance depends on at most two sites, and every site must be covered to distinguish consecutive positions of the transition. A fluorine at the earlier site and a chlorine at the later site give a distance that reads both bits. Pair neighbouring sites and reuse one site for the last pair to obtain a fixed plan. Each pair can distinguish at most three intervals of transition positions. Choosing the two sites to divide the remaining interval as evenly as possible gives the adaptive bound, since three readings separate at most 27 possibilities. [ThresholdReads](TetraStereo/Combinatorics/ThresholdReads.lean) proves the abstract bounds.

Run `python3 -B validation/ring-chronology/check_diamond_threshold_chain.py` to check the integer geometry for 2 through 10 sites and 27 sites. Add `--rdkit` for 124 coordinate readbacks at 2 through 6 sites. This model fixes the carbon skeleton and omits hydrogens from the contact test. The calculation makes no claim of chemical stability.

## Recovery from a single view

[What can one view of a ring determine?](docs/research-notes/all-views.md) gives the connectivity criterion under generic placement hypotheses and an exact test for exceptional directions. For a fixed connected placement with nonzero bonds, at most two extra weighted centroid distances separate all compatible geometries across all views, allowing global reversal and translation in depth. The weights may use the input placement.

Six Lean modules contain 53 kernel-only checks covering the connectivity argument under its hypotheses, the ring corollary and the linear lemmas. The [written proof and numerical study](docs/research-notes/view-note.pdf) give the geometric reduction, sharp counts for sugars and the limits of the model. The [molecular replay](docs/papers/data/all-views/reports/molecules.json) checks 175 one-site changes on five synthetic glucans.

## Projected rings and orientation-sensitive measurements

A single ideal projection of a 72-carbon ring with six double bonds permits all but the all-Z pattern. The general construction realizes prescribed finite lists of indexed E/Z patterns and depth-reversed multiplicities with additional Z sites. In a separate symmetric model of saturated rings, the sharp order for mirror detection is six and the single-template reconstruction order is eight. Both results combine written proofs and finite computations. The mixed R/S, E/Z and M/P reader is experimental. [Scope, witnesses and replay](docs/research-notes/projected-rings.md)

## Common ring shapes and stereochemical constraints

For the studied octamethylcyclooctadecane, the exactly staggered diamond-lattice enumeration gives 1,088 indexed carbon placements and 254 assignments. The missing pair passes every seven-site projection. With free torsions at ideal lengths and angles, one backbone fits at most 192 assignments, and a certified backbone together with its reflection fits all 256. This bound assumes the stated nonbonded clearances and an H–H cutoff from 188.8 to 200.5 pm. Allowing a different shape per configuration gives witnesses above 212 pm. [Proof, model and replays](docs/research-notes/ring-shapes.md) · [Coordinates and names](docs/papers/data/ring-flex/chemistry/molecules/)

Lean proves the [conditional reduction to a covering problem](TetraStereo/Combinatorics/BackboneCapacity.lean) and [logic of linked chairs](TetraStereo/Combinatorics/DiamondChairLogic.lean). The geometric exclusions and finite searches have separate written and executable arguments. The molecular replay checks 2,048 CIP assignments per 256-record collection and parses 256 names with OPSIN. These computations do not establish a general naming theorem.

## Correlations, mirrors and exact cover

For a single binary configuration under the specified dihedral action, distinguishing it from its mirror can require seven signs in a product averaged over common registrations. Two general configurations can require eight. The [ring proof](docs/research-notes/intrinsic-signs-note.pdf) and [branched example](docs/research-notes/intrinsic-forks-note.pdf) describe different symmetry groups. [OddCorrelation.lean](TetraStereo/Combinatorics/OddCorrelation.lean) checks conditional algebraic steps.

Separate constructions recover the number of indexed exact covers from shared atom correspondences, from products of local signs, and from linked chair assignments. A 101-rung ladder gives the same count by all the checked carbon and chair routes. These statements concern specified records, with physical realization addressed separately in the geometric studies. [Examples, proofs and replay](docs/research-notes/symmetry-and-counting.md)

## Reconstructing populations under one ring correspondence

When a set of independent draws shares one unknown rotation or reversal, how many draws must the exact joint probability table cover to identify a population? For rational weights the sharp worst-case bounds are **10** across all sizes, **8** for odd sizes and **4** for odd prime powers. A competing population can have real weights. These are identification bounds given exact probabilities. The [research note](docs/research-notes/dihedral-populations-note.pdf) gives the full mathematical argument. [Lean](TetraStereo/Combinatorics/DihedralPhase.lean) checks conditional phase identities used in it.

In two synthetic nine-site models, all 382 three-draw patterns agree in probability and 3,834 of 7,241 four-draw patterns differ. The replay checks 94 poses under 18 carbon maps. A separate pair on 1,050 positions agrees through nine draws and separates at ten. [Examples](docs/papers/data/dihedral-populations/examples/) · [Comparison tool](tools/stereo_orbit_law.py) · [Exact replay](validation/ring-chronology/check_dihedral_population.py)

## Encoding E/Z assignments with independent groups

Two 108-carbon ring records allow the same 16 indexed assignments. With at most three settings per independent group the least probable assignment has probability at most 1/27. Two four-state groups can give every assignment probability 1/16. The construction assumes independent choices of positions and specified flanking carbon comparisons. The synthetic coordinates make no claim about measured occupancies or stability. [Mathematical note](docs/research-notes/tetrahedral-tethers-note.pdf) · [Lean sampling result](TetraStereo/Combinatorics/TernarySampling.lean) · [Assembly proof](TetraStereo/Combinatorics/StereoAssembly.lean) · [Solver](tools/stereo_assembly.py) · [Compiled examples](docs/papers/data/tetrahedral-tethers/compiled/records.tsv)

## Isotope patterns on cubane

In the rigid cubane model each vertex carries a five-carbon arm. Ten carbon-13 labels occupy four distances along the arms, distributed as four, two, two and two. To test for chirality, compare the labelled cage and its mirror under all 24 proper rotations of the cube. Each of the four ways of keeping three distances admits a matching rotation. The four distances together admit none. The 16 rows below the header in the comparison table cover every subset, including the unlabelled control. The theorem concerns the labelled rigid skeleton. [Comparison table](docs/papers/data/cubane-isotope-chirality/isotope-projections.tsv) · [Coordinates and structures](docs/papers/data/cubane-isotope-chirality) · [Lean proof](TetraStereo/Combinatorics/RigidCubaneRegistration.lean) · [Molecular replay](validation/ring-chronology/check_cubane_isotope_chirality.py)

## Cyclic sugar names and mirror symmetry

For a two-residue cycle, each residue can accept a glycosidic bond at one of four positions and has five specified local hands. That gives 128 choices per residue. Exchanging the two residues identifies reversed listings, leaving 128 × 129 / 2 = **8,256** unordered pairs with repetition. All generated substitutive names are distinct. Both the project reader and OPSIN 2.10.0 recover the input stereochemical graphs. The enumeration includes 64 self-mirror cases and 4,096 enantiomer pairs. This tests graph recovery within the stated family. Preferred IUPAC name selection is a separate question. [Names and structures, compressed TSV](docs/papers/data/cyclic-glucan-names/all-cyclic-disaccharides.tsv.gz) · [Writer](tools/name_cyclic_aldose.py) · [Reader](tools/read_cyclic_polyol_name.py) · [Exhaustive replay](validation/ring-chronology/check_all_cyclic_disaccharide_names.py)

On longer alternating D/L glucan rings, the smallest number of repetitions needed for a mirror correspondence to return every site to its starting position can grow without bound. The molecular examples include rings of 4, 8 and 16 residues. [Mapping records](docs/papers/data/glycan-mirror-registration/macrocycle-mirror-mappings.tsv) · [Lean proof](TetraStereo/Combinatorics/CyclicMirrorPeriod.lean)

## What a triene observation preserves

An observation can permit several geometries of a triene. To answer a later question about several sites, all its conditions must hold in the same geometry. The registered coordinate record contains 20 poses with four distinct E/Z patterns. The replay compares 729 joint observations and tests the effect of reordering the poses. The synthetic crystallographic records also show how allowing separate choices for the two carbons of a tether changes the possible assignments. [Coordinate record](docs/papers/data/triene-coordinate-record/registered-poses.json) · [Pose and disorder records](docs/papers/data/triene-observation-design) · [Common-realization proof](TetraStereo/Combinatorics/CommonRealization.lean) · [Coordinate replay](validation/ring-chronology/check_triene_coordinate_record.py) · [Disorder replay](validation/ring-chronology/check_triene_cif_disorder.py)

Related tests ask whether multiple observations can be matched by one rotation or reversal of a ring, how far local comparisons must extend, and how the correspondence carries the hands of two metals connected by three bridges. [Cyclic alignment reader](tools/cyclic_feature_registration.py) · [Polyene comparisons](docs/papers/data/registration-distance) · [Coordination structures and measurements](validation/ring-chronology/dinuclear-helicate-structures/README.md)

## Rule 1a comparisons on ring alkenes

Lean proves that two canonical sphere comparisons which agree through the first strict decision give the same priority at that decision. The molecular theorem specifies how the atomic numbers, bond orders and duplicate entries supply the matching rows. The experimental alkene reader compares priorities from fresh endpoints. The research includes structures that test how the first return around a ring changes a comparison. [Rule 1a theorem](TetraStereo/Engine/RingRule1aWindow.lean) · [Molecular conditions](TetraStereo/Engine/RingChemicalPriorityWindow.lean) · [Reader](tools/fresh_alkene_assignment.py) · [Ring examples](docs/papers/data/programmed-ring-returns)

### Replaying the December 12 results

Use Python 3.12 with RDKit 2025.09.6 and NumPy. The crystallographic disorder replay also needs Gemmi 0.7.4. The full sugar enumeration takes the OPSIN 2.10.0 command-line JAR supplied via `OPSIN_JAR`. The following commands run from the repository root.

```sh
python3 validation/ring-chronology/check_cubane_isotope_chirality.py
python3 validation/ring-chronology/check_cyclic_aldose_reader.py
python3 validation/ring-chronology/check_all_cyclic_disaccharide_names.py --opsin-jar "$OPSIN_JAR"
python3 validation/ring-chronology/check_triene_coordinate_record.py
python3 validation/ring-chronology/check_triene_cif_disorder.py --read-dir docs/papers/data/triene-observation-design
python3 validation/ring-chronology/check_fresh_alkene_assignment.py
```

## Ring bends at fixed bond lengths

Fix a strictly convex planar polygon and read each group of four successive vertices in the same cyclic direction. Use the sign of their oriented volume, with zero for four coplanar sites. A nonzero word occurs in every neighbourhood of this polygon, with the original side lengths, exactly when deleting its zeros leaves at least four cyclic changes of sign. The planar polygon supplies the all-zero word. Four free bends with all other bends zero admit just the two alternating patterns. Five free bends admit ten strict patterns and six admit 32. These are counts of signed records for specified sites.

**Why four changes suffice.** Project the ring onto its starting plane. Put the origin inside the projected polygon and normalize each edge line to the affine function that vanishes on the edge and equals one at the origin. The planes interpolating the heights of successive triples differ by a multiple of the function for their common edge. Those multiples sum against the edge functions to zero around the ring. Conversely, any such relation constructs compatible heights. Convexity makes each multiplier's sign the corresponding bend sign, up to a common choice of orientation. [Exact height constructor](tools/ring_torsion_signs.py)

The normalized edge functions correspond to the cyclically ordered vertices of the polar polygon. A relation needs equal weighted centroids on the positive and negative vertices. A line separates two single blocks of opposite signs, ruling out words with fewer than four changes. Four alternating vertices have crossing chords, which give a relation with the required signs. Give all other requested nonzero positions sufficiently small coefficients of their required signs. Adjust three of the four original coefficients to restore the relation. Those three polar vertices are noncollinear, so this adjustment exists and preserves their signs. Coefficients at the prescribed zeros stay zero. Related four-flattening theorems give earlier necessary conditions for polygons. [Craizer and Pesco](https://doi.org/10.1007/s00454-019-00136-4)

**Why the original lengths can be kept.** The same three coefficients can be solved for smoothly as the planar projection varies near its starting position. The resulting heights therefore vary smoothly and retain all prescribed zeros. Scale those heights by a small positive parameter. At scale zero, the squared side lengths have independent derivatives in the planar coordinates. A dependence would require scalar multiples of the two incident edge vectors to balance at each vertex, where those vectors are nonparallel. The implicit function theorem now lets the projection vary to keep every spatial side length exactly fixed. For sufficiently small positive scales the strict signs persist, and convexity of the projection keeps the ring embedded. The executable constructs rational witnesses at fixed projection. The length-preserving conclusion uses this mathematical argument.

For an explicit check, start with the planar pentagon whose successive vertices are (0, 0), (2, −1), (4, 0), (4, 2) and (0, 2). Rotate only the second vertex about the line through the first and third. Its coordinates become (2, (t² − 1)/(1 + t²), −2t/(1 + t²)). All five side lengths stay fixed. In cyclic order the five oriented determinants are (−q, q, 0, −q, q) with q = 16t/(1 + t²). For small positive t, the pentagon realizes four sign changes and one exact zero.

**What the checks cover.** The rational replay checked 29,403 word/projection combinations on polygons with four through eight vertices, including nonconvex controls, and reconstructed 9,609 exact witnesses. The crystallographic replay reads four sign changes in the fructofuranose ring of sucrose, six in its glucopyranose ring, and six in each of seven glucose rings of β-cyclodextrin. [Exact sign census](validation/ring-chronology/check_ring_torsion_signs.py) · [Crystal readings and sources](validation/ring-chronology/check_crystal_ring_torsions.py)

**When an achiral intermediate is compulsory.** In the five-carbon example, two diagonal bars triangulate the five-bond perimeter. Modulo proper rigid motions, two real hinge parameters describe the embedded shapes. Reflection negates both parameters. Exchanging the two outer carbons and their two neighbours interchanges and negates the parameters. Their difference therefore survives relabelling and changes sign at the mirror. Every path from a chiral shape to its mirror must meet the diagonal where the parameters are equal and the shape has a mirror symmetry. The exhibited path crosses it at exactly **11/12** of the elapsed parameter time. Marking outer carbon D removes that exchange, leaving the origin as the sole achiral shape. The same path avoids the origin. Here chirality refers to superimposing an individual rigid shape on its mirror. The path itself is a flexible interconversion in a geometric bar model. [Symbolic check of the whole motion](validation/ring-chronology/check_puckering_mirror_motion.py) · [Lean theorems about mirror paths in a coordinate chart](TetraStereo/Combinatorics/MirrorMotionChart.lean)

## Testing an encoding against allowed motions

Fix the constitution, its isotope and bond labels, and the space of allowed labelled realizations. Suppose the allowed motions are the continuous paths in that space. A permitted relabelling of all atoms must preserve the model in both directions. Two states then represent the same configuration if there is a path from the first to one permitted relabelling of the second. The same atom correspondence applies to every observed site. A rigid tetrahedron, a flexible ring with collision constraints and a molecule with an imposed energy bound can have different sets of allowed paths. The model must express the intended chemistry before its configuration classes can be used to judge a descriptor.

**What Lean proves.** Partition the allowed space into finitely many nonempty connected cells. Join two cells if one contains an allowed point in the closure of the other. Reachability in that graph is equivalent to membership in the same connected component. In a locally path-connected space, applying this test to the permitted relabellings of the target decides the path question once the cell graph and relabellings are supplied. The contact must be an allowed geometry. For instance, two opposite tetrahedral hands can both approach a planar geometry that their model excludes. [Cell and relabelling theorems](TetraStereo/Combinatorics/ConfigurationSpaceCells.lean)

**How this tests every realization.** For a finite constitution with a realization space defined by polynomial equations and inequalities over the real algebraic numbers, classical algorithms give the connected cells and decide their contacts. Boolean combinations and real quantifiers are allowed. For algebraically specified endpoints, test each of the finitely many effectively computable permitted relabellings. For a family with parameters, require an effective semialgebraic description of the relabelling action as well. Decompose with the parameters first and test contacts within each fixed parameter value, so a path obeys the same constraints throughout. [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2)

If equality of two codes is also effectively semialgebraic, search for either type of disagreement. Two distinct configurations with equal codes witness lost information. One configuration with unequal codes witnesses dependence on the choice of representative. An empty disagreement set establishes exact agreement for every realization and parameter in that constitutional model. This is a decision result in principle. The project supplies the Lean reduction and selected molecular replays. General chemical correctness of CIP ring assignments and experimental interconversion rates remain open questions outside this test.

**Chlorine isotope control.** In RDKit 2025.09.6, the carbon in both `F[C@H](Cl)Cl` and `F[C@@H](Cl)Cl` is unassigned. For `F[C@H]([35Cl])[37Cl]` the carbon reads R, and reversing its tag gives S. The isotope labels remove the chlorine exchange from the permitted relabellings.

**What a partial observation tells us.** On a five-ring spiro skeleton, observe one positive and one negative local hand. Recording them at adjacent sites is distinct from recording them two sites apart under every symmetry of the skeleton. Yet each observation allows the same six of the eight complete configurations. The two excluded configurations have the same hand at every site. In any other pattern, some adjacent pair has opposite hands. The same holds for pairs two sites apart because the diagonals also form a connected five-cycle. Across 36 constitutions the replay checked 1,416 complete and 1,715 partial inputs, repeated each after atom renumbering, and found 471 distinct records of site constraints and 470 distinct sets of completions. These counts concern configurations of the specified local frames under molecular graph symmetries. [Independent atom-map replay](validation/ring-chronology/check_spiro_canonical_orbits.py) · [Reader](tools/spiro_chain_parity.py) · [Lean results for shared rings](TetraStereo/Combinatorics/AnchoredRingExchange.lean)

Run the spiro replay from the repository root with RDKit 2025.09.6 and NumPy installed.

```sh
python3 validation/ring-chronology/check_spiro_canonical_orbits.py
```

The shared-junction study also deposits coordinate and ligand-comparison controls for ring alkenes, closed spiro rings and a crystallographic scaffold. [Structures and readings](docs/papers/data/shared-ring-junctions) · [Crystal replay and source](validation/ring-chronology/check_crystal_spiro_parity.py)

## When six child descriptors give opposite alkene assignments

Two computed alkenes have identical auxiliary descriptors at all six children of their branched arms. In one structure the left fork reads *r* and the right reads *R*. In the other the forks read *R* and *r*. The arm with the ordinary stereogenic fork takes priority under Rule 4a. That switch gives **E in the first structure and Z in the second**. Reflection preserves each alkene assignment. The coordinate table gives the four readings under the names beginning with `same-auxiliaries`. [Endpoint readings](docs/papers/data/tied-child-ring/parent-3d/endpoints.tsv) · [Coordinates](docs/papers/data/tied-child-ring/parent-3d/coordinates.sdf) · [Coordinate replay](validation/ring-chronology/check_tied_parent_coordinates.py)

Across four related ring templates, the comparison covers **4,495 distinct canonical SMILES** at a fixed alkene face. The two sorting procedures differ in how they order children whose priorities were established earlier. The rank test checks all 4,495 observations under each procedure. The finite result characterizes these templates. A general chemical justification for choosing a procedure remains open. [Rank table](docs/papers/data/tied-child-ring/ranks.tsv) · [Lean theorem](TetraStereo/Combinatorics/EndpointRankSeparation.lean) · [Two sorting procedures](tools/centres_rule4a_inheritance.py)

To reproduce the rank check from the deposited observations, run this command from the repository root with Python 3.11+ and RDKit 2025.09.6.

```sh
python3 validation/ring-chronology/check_endpoint_rank_separation.py --observations docs/papers/data/tied-child-ring/orbits --table /tmp/stereolib-endpoint-ranks.tsv
```

The coordinate replay uses a JDK, NumPy, RDKit and three pinned Java inputs plus the original sorter source. The driver checks the supplied files before comparing the two sorting procedures. [Centres 1.0](https://github.com/SiMolecule/centres/releases/download/1.0/centres.jar) · [Sorter source](https://github.com/SiMolecule/centres/blob/aaed608ee1d917fcd5f72964d9ca6227bd790804/core/src/main/java/com/simolecule/centres/rules/Sort.java) · [Jmol 14.29.17](https://repo.maven.apache.org/maven2/net/sourceforge/jmol/jmol/14.29.17/jmol-14.29.17.jar) · [Jmol sources](https://repo.maven.apache.org/maven2/net/sourceforge/jmol/jmol/14.29.17/jmol-14.29.17-sources.jar)

A separate coordinate panel compares Jmol, RDKit and pinned Centres 1.0 across 81 structures. In six cases Jmol and Centres assign opposite E/Z descriptors. The deposited table identifies each molecule and its readings. [81-structure census](docs/papers/data/unmarked-fork-order/census.tsv) · [Atom readings](docs/papers/data/unmarked-fork-order/atoms.tsv)

Related coordinate and isotope studies are available with their input structures and comparison tables. [Isotope placements on carbon cages](docs/papers/data/carbon-isotope-cages) · [Prism isotope masses](docs/papers/data/prism-isotope-masses) · [Isotopes on side chains](docs/papers/data/pendant-isotope-rows) · [Late isotope decisions](docs/papers/data/late-isotope-forks) · [Endocyclic alkene controls](docs/papers/data/endocyclic-fork-controls) · [Three-child ring census](docs/papers/data/three-child-ring/census.tsv)

## When isotope comparisons give a cycle

A computed tetrahedral carbon carries four arms that differ in isotope content. Permuting the branches in its SMILES and adjusting the tetrahedral token preserves the configured molecule. In the connected carbon-13 example (`four-pyridyl-C13` in the table), pinned CDK/Centres 1.0 gives R for 12 presentations and S for 12. RDKit 2025.09.6 gives S for all 24. A three-arm control exposes the underlying pairwise comparisons directly. A outranks B, B outranks C and C outranks A. A Lean theorem rules out a transitive order with these three signs. A second theorem classifies the insertion sort on all 64 strict orientations of four ligands. These observations establish a problem with the pinned assignment procedure. An independent chemical justification is still needed to choose a general mass convention for duplicate atoms. [All input SMILES and readings](docs/papers/data/isotope-priority-cycle/serializations.tsv) · [Pairwise comparisons](docs/papers/data/isotope-priority-cycle/cycles.tsv) · [Cycle theorem](TetraStereo/Combinatorics/IsotopePriorityCycle.lean) · [Four-ligand theorem](TetraStereo/Combinatorics/TetrahedralPriorityTournament.lean)

The following command reads the three-arm example from a fresh root. Use Python with RDKit 2025.09.6. The independent Java replay takes the pinned Centres 1.0 release jar and checks its digest before comparing the same physical ligands. [Python reader](tools/fresh_isotope_priority.py) · [Java replay driver](validation/ring-chronology/check_cyclic_isotope_priority.py)

```sh
python3 tools/fresh_isotope_priority.py 'C(N=C1C=C1)(N=C1[12CH]=C1)(N=C1[13CH]=[13CH]1)c1ccccn1' --end 0 --ports 1 5 9
```

## Carbon-13 sites in dodecahedrane

One ¹³C in the ideal dodecahedrane cage gives four distinct ligand priorities through Rule 2 at 12 of its 20 carbons. With two labels, 60 of the 190 indexed placements give four distinct priorities at every carbon. The census covers all 2²⁰ indexed placements and records results by enrichment level. The coordinate replay checks whole-molecule RDKit letters for selected geometries. The prism data mark the larger cases where only the priority test ran. [Counts](docs/papers/data/carbon-isotope-cages/counts.tsv) · [Site-by-site readings](docs/papers/data/carbon-isotope-cages/strict-sites.tsv) · [Coordinate models](docs/papers/data/carbon-isotope-cages/dodecahedranes.sdf) · [Enumeration and independent counting checks](validation/ring-chronology/check_dodeca_isotope_counts.py)

Separate reconstruction work compares ring paths by the ancestors they revisit. Lean proves deletion and recovery under explicit component-reconstruction hypotheses. A molecular test examines all 672 choices of root on the 112 connected six-site graph types. [Root-deletion theorem](TetraStereo/Combinatorics/RootDeletionDeck.lean) · [Six-site replay](validation/ring-chronology/check_ancestor_return_inverse.py) · [Cactus port test](validation/ring-chronology/check_cactus_port_inverse.py)

## December 10, 2026 public checkpoint

The alkene endpoint census records 452 ligand comparisons on 226 isotope-labelled hydrocarbon skeletons. Atomic number decides 332, and direct isotope substitution distinguishes the remaining 120 after an unlabelled exchange. The expanded tetrahedral fork panel records 560 presentations and preserves all 384 earlier readings. Six Lean modules cover the combinatorics of direct isotope marks, alkene carrier exchanges and the transport and counting of ligand comparisons. These modules matched the sources of successful focused builds. [Endpoint data](docs/papers/data/alkene-endpoint-comparisons/tree.tsv) · [Fork controls](docs/papers/fork-class-priority.md) · [Lean sources](TetraStereo/Combinatorics) · [Verified research commit](https://github.com/graviterra/stereolib/commit/7a7491c754414934cbb275a679bb32a434c5c16d)

Recent studies also give exact reconstruction results for particular ring families and document four pairs of glycan structures with identical computed systematic names. [Recovering ring configurations](docs/papers/ring-configuration-recovery.md) · [Glycan records and replays](docs/papers/glycan-name-collisions/README.md)

## Six labelled vertices

For simple graphs on six labelled vertices, spatial-graph homology together with all ordered six-cycle types classifies straight-edge motions with variable lengths and angles and no continuous local stereo constraints. An exact Python comparison covers 156 graph types and 3,120 general-position point-order types. The proof explains why these cases cover all embeddings. A separate coordinate certificate gives exactly 28 classes for a five-clique with an additional vertex attached to two clique vertices. These are results about motion of a graph in space. The status of the IUPAC evaluator is unchanged. [Theorem and examples](docs/papers/six-vertex-subgraphs.md) · [Independent 28-class certificate](docs/papers/six-vertex-28-certificate.md)

## Straight-bond ring motions

The 48 deposited diether structures give 36 configurations under straight-bond motion with four continuously preserved tetrahedral configurations. Their mirrors bring the total to 46. For a fixed atom correspondence, the general reduction removes pendant trees while retaining the required local geometry on the ring skeleton. Lean verifies the local cone algebra. The whole-graph extension is proved in prose. For graphs with one cycle, the reduction applies at every ring length. The executable classification covers three through seven ring atoms. These results use variable bond lengths and angles and do not change the scope of the IUPAC evaluator. [Proofs, bounds and replays](docs/papers/ring-motion-replays.md)

## Ring embeddings at fixed E or Z

For every nonnegative *M*, a construction with 12*M* + 10 carbons per ring realizes at least 2*M* + 1 embeddings at each fixed alkene assignment. Lean verifies the crossing and index arithmetic. The geometric closure argument and the classical invariance of linking number complete the mathematical argument. On a fixed C₆₄ skeleton, exact link invariants distinguish at least 49 embeddings at E and 49 at Z. The quantum evidence covers seven per descriptor using unlabelled parent minima and reflected coordinates with isotope labels applied afterward. These results concern what a local assignment can encode. Chemical completeness of the ring evaluator remains open. [Report, diagrams and reproduction package](docs/papers/alkene-whitehead-stereochemistry.md)

## Preserving partial ring geometry during structure exchange

On the C₄₆H₇₆ cage, two distinct Standard InChIs encode disjoint sets of 20 complete configurations yet give the same canonical SMILES after ordinary RDKit 2025.09.6 import, even with newer stereo perception. That setting preserves all 40 fully specified records and 504 of the 621 records overall. Starting from each original identifier, the recovery tool preserves all 621 through an ordinary SMILES round trip with newer perception. [Partial observations and replay](docs/papers/partial-ring-stereochemistry.md)

For a separate family of alternating rings of CH and two-coordinate N, the parity of the cis count and the presence of a CH–CH single bond determine whether ordinary directional bonds can express every frame and how many explicit hydrogens are needed. [Exact criterion and 4,096-case check](docs/papers/cyclic-directional-smiles.md)

## Three alkene spokes on four bridgeheads

In the C₄₆H₇₆ cage, tracing any two spokes gives a walk that either returns to the starting bridgehead or reaches its twin. The A–B and B–C readings determine C–A. Four computed geometries realize the four allowed signatures at the same bridgehead hands. For variable hands, the three alkene frames and four local hands give 40 configurations up to exchanges of equivalent bridgeheads. A doubly ¹³C-labelled tracer recovered the parent class from SMILES in all 512 tested round trips. The mixed conformers are high in energy on the GFN2-xTB surface. Their experimental lifetimes remain open. [Network proof, structures and identifier comparison](docs/papers/alkene-network-switching.md)

## Counting circuits in cyclic polyalkenes

Between each neighboring pair of C=C bonds, two equal carbon chains can exchange names.
Lean proves that the parity of the same-side chain exchanges classifies the indexed alkene
frames for every positive ring length. Leaving one frame unspecified permits both classes.
In coordinates the two possibilities can be read by tracing one chain: it returns to its
start after one lap, or to the opposite chain and needs a second lap.

On four longer-chain triene and tetraene models, the isotope replay covered 13,440 single-mark-per-pair
placements and 512 coordinate-free SMILES readouts with unequal isotope patterns. The archived
GFN2-xTB coordinates and vibrational spectra support local minima for both classes on each of
those two skeletons. Experimental interconversion barriers and lifetimes remain open.
[Proof, molecular controls and structures](docs/papers/alkene-circuit-parity.md)

## Isotope placement in cross-linked alkene cages

Two constitutionally equivalent methylenes in a computed C₂₄H₄₀ cage give E and Z on
separate ¹³C substitutions at fixed coordinates. In the four-arc family with unequal lengths,
a single isotope inside a long arc selects its two attachments precisely when |2t − u| < v,
where u and v are the long and short lengths in bonds and t is measured from the left junction.
The report derives the molecular comparison by hand. Lean checks the interval and when it
contains an integer site. The molecular replay checks 14,080 single-label frames, including
768 equal-distance frames, and 1,024 two-label controls. The 11/3 prediction is a separate
check beyond the original length range.
[Report and reproducible checks](docs/papers/crosslinked-alkene-equal-arrivals.md)

The public bridge reader also distinguishes bridge-cis and bridge-trans dispositions in
[10.10]betweenanene. This geometrical distinction can be read before assigning CIP priorities.
[Betweenanene analysis](docs/papers/betweenanene-bridge-stereochemistry.md) ·
[Lean replay](validation/ring-chronology/BetweenaneneReplay.lean)

## Constitutional priorities across alternative ring drawings

A new opt-in constitutional reader makes the prepared graph independent of admitted Kekulé
bond-order changes on perfectly matched mancude components. Lean proves equality for every
observation on that prepared graph, including full recursively sorted keys, ties and geometric
readouts, at arbitrary component size and fusion topology. The hypotheses preserve connectivity,
atom numbering, bond-record order and each atom's incident double-bond count, and require both
written inputs to pass admission. Copies use feasible-partner mean atomic numbers, the 2018
attachment-distance proposal for multiple-bond copies, and zero isotope mass; real atoms retain
their isotope masses. This proves representation invariance of that construction, not universal
chemical correctness. Components with an unmatched site remain outside this reader.
[Construction and invariance theorem](TetraStereo/Engine/RingMancudeConstitution.lean) ·
[Feasible partners](TetraStereo/Engine/RingMancudePositions.lean)

The discriminating molecule is F–CH=C(2-pyridyl)₂. The earlier represented-atom distance reader
assigned opposite E/Z labels on opposite Kekulé drawings despite the identical substituents.
The new reader ties the unenriched arms on all four drawings. Carbon-13 enrichment at either
attachment or two bonds farther into an arm selects that arm consistently. A separate rational
leaf theorem characterizes exactly when ancestor atomic-label words can recover copy flags;
a charged cyclic ether shows that no ancestor depth always suffices.
[Copy-identity proof](TetraStereo/Engine/RingRationalLeaves.lean) ·
[Molecular replay](validation/ring-chronology/MancudeConstitutionReplay.lean) ·
[Copy-identity controls](validation/ring-chronology/RationalLeafReplay.lean)

## Which ambiguity can affect a constitutional result?

On the supported nonmancude isotope-aware alkene intake, Lean derives full-key independence
from every modeled mixed real/duplicate precedence on a fixed outward digraph. The proof uses
valence to recover copy flags from addressed atomic labels and child presence; it places no
bound on ring size, bridges or path length. It fixes the distance observer, within-class distance
order and unavailable-comparison fallback. Fractional duplicate labels and later stereochemical
rules have separate obligations. In particular, the saved cis octyl and decyl structures still
give Z from independent roots and E when entered from the opposite alkene carbon. The source
choice for that return remains open.
[Valence domain](TetraStereo/Engine/RingAlkeneValence.lean) ·
[Recursive policy independence](TetraStereo/Engine/RingAlkeneValencePolicy.lean)

For retained trees outside that domain, a finite decision-tree search computes exactly the
outcomes of all shared mixed policies, including unsuccessful reads. A further theorem decides
which finite transcripts extend to a globally transitive policy on both infinite distance chains.
A synthetic two-ether graph permits S,S; R,S; and R,R at its two retained auxiliary sites, while
transitivity excludes S,R. These are constitutional-reader and local-frame results; they do not
select the chemically correct policy or establish later-rule coverage.
[Exact search](TetraStereo/Engine/RingMixedPolicySearch.lean) ·
[Reader connection](TetraStereo/Engine/RingMixedPolicyReport.lean) ·
[Transitive extension](TetraStereo/Engine/RingTransitivePolicy.lean)

## Coupled oxime readings and reconstructed roots

The opt-in cyclic oxime reader recovers seqCis and R on the supplied Blue Book methyl geometry.
For recognized alkyl profiles, the unbounded profile theorem identifies when a pendant passes
exactly one ring direction. Its geometry theorem takes the four computed ray orders as
hypotheses; deriving those orders for every admitted raw graph remains open. These scoped
interfaces leave the single-bond hydrogen-consensus endpoint unchanged.
[Oxime reader](TetraStereo/Engine/RingCyclicOxime.lean) ·
[Source and theorem scope](validation/ring-chronology/random-rings/endocyclic-closure/coupled-oxime.md)

On the Blue Book alcohol, two retained paths distinguish construction-root distances,
auxiliary-focus distances and rebuilding afresh: their paired readings are respectively R,R;
R,S; and S,S. The path-specific auxiliary letters are predictions of those procedures, not
letters supplied by the source. A general path-reversal theorem identifies real occurrences
across construction roots and characterizes unique neighboring occurrences by a graph bridge.
It does not establish equality of complete ligand keys after rebuilding.
[Path reversal and bridge theorem](TetraStereo/Engine/RingPathReversal.lean) ·
[Reconstruction witnesses and census](validation/ring-chronology/random-rings/endocyclic-closure/closure-reconstructed-roots.md)

## Cumulene interactions at every positive order

The public reader now has an end-to-end theorem for the constructed ring family. For every
positive integer `k` and every valid selection of its `k` interior bonds, the reader returns
the following descriptor on the supplied geometry.

| Order | Any interior duplicate pair retained | All interior pairs suppressed |
| --- | --- | --- |
| Odd | seqTrans | seqCis |
| Even and positive | m | p |

Two selections give different public descriptors exactly when one suppresses the whole
interior and the other retains at least one pair. Order zero has just the empty selection
and gives p. The scope is the generated formal graphs, supplied coordinates and terminal
copy convention. Universal IUPAC chemical completeness remains open.
[Public descriptor and equivalence theorems](TetraStereo/Examples/CumuleneRingEndTheorem.lean) ·
[Family construction](TetraStereo/Examples/CumuleneRingFamily.lean)

Exchanging the two ring arms and their attached hydrogens preserves every field of the
constitutional comparison. The live planner therefore reaches the same physical donor on
both paths. Its four neighbors sort with opposite permutation parities on those paths.
Full suppression switches which path has even parity. The public theorem carries that
result through the terminal geometry to the descriptor above.
[Arm exchange](TetraStereo/Examples/CumuleneRingExchange.lean) ·
[Physical donor order](TetraStereo/Examples/CumuleneRingDonorOrder.lean) ·
[Ranked donor address](TetraStereo/Examples/CumuleneRingRankedAddress.lean)

The public interaction query counts, modulo two, the subchoices that give a specified
descriptor or an undetermined reading. Lean proves that the coefficients reconstruct the
public result on every admitted selection. An independent replay compares full donor trees
over 539 selections. The public descriptor replay exhausts orders 1, 2 and 8 and tests the
two extremes and each single retained bond at orders 9, 12 and 15.
[Public interaction theorem](TetraStereo/Engine/RingAlkeneAuxiliary.lean) ·
[Tree replay](validation/ring-chronology/CumuleneRingTrees.lean) ·
[Descriptor replay](validation/ring-chronology/CumuleneRingFamily.lean)

## Which interior bond changes the final descriptor?

For any raw cumulene request where the retained-interior convention assigns a descriptor,
Lean proves an exact criterion. Consensus over interior choices fails if and only if the
audit returns a bond and a background selection. Replaying that background gives the original
descriptor. Counting one additional interior bond once gives a different descriptor or leaves
the reading undetermined. The background matters when several changes interact. On the cyclic
ethyl triene at seed 41984, the background is empty and changing only bond 2–3 takes E to Z
on both the saved geometry and its mirror. Which treatment the chemical rules prescribe on
this structure remains open.
[Public theorem](TetraStereo/Engine/RingAlkeneAuxiliary.lean) ·
[Search and correctness proof](TetraStereo/Engine/RingCorePolicyChange.lean) ·
[Molecular replay and interacting-bond control](validation/ring-chronology/CumuleneInterior.lean)

A separate theorem reduces the work needed for the planar reference comparison. Only core
bonds that can remove a reachable multiple-bond duplicate can change the projected occurrence
tree. Varying those bonds gives the same consensus as varying all core bonds. If the tree
contains no such copy, a single reading suffices. The cyclopropane control checks this case.
[Projection theorem](TetraStereo/Engine/RingCoreCopies.lean) ·
[Molecular control](validation/ring-chronology/CoreCopies.lean)

## December 2 occurrence-relative auxiliaries and core copies

The new `Engine.ringAlkeneAuxiliaryBond?` ranks alkene ends through occurrence-relative
Rule 3, including reciprocal dependencies between remote double bonds. The separate
`ringAlkeneStereoFromRaw?` also uses supported tetrahedral donors to return E/Z or
seqCis/seqTrans. These extend the opt-in alkene routes; they do not replace the single-bond
hydrogen-consensus report. Molecular proofs cover the written cyclobutane diene, a bridged diene
and a fused triene. The target-bond noninterference theorem allows every change to that bond's
own auxiliary observations without changing its end priorities.
[Evaluator and theorems](TetraStereo/Engine/RingAlkeneAuxiliary.lean) ·
[Molecular laws](validation/ring-chronology/AlkeneAuxiliary.lean)

Cumulene APIs now distinguish a chosen descriptor from copy-policy consensus. The project's
conditional reader counts each direct terminal C=C once and retains ordinary interior duplicates.
`ringCumuleneInteriorConsensus?` varies only interior choices; the stricter
`ringCumuleneInvariantDescriptor?` varies terminal choices too. A new localized-carbenium triene
separates these conventions: retained interior copies give E where single interior edges give Z
on its cyclic ethyl control. Centres and Jmol disagree on these saved structures. The kernel
checks the relevant molecular comparisons; agreement with either implementation is not source approval.
[Core-copy policies](TetraStereo/Engine/RingCoreCopies.lean) ·
[Discriminating molecular controls](validation/ring-chronology/CumuleneInterior.lean) ·
[Source interpretation and replay limits](validation/ring-chronology/random-rings/alkene-auxiliaries/README.md)

Rule 3 observations belong to actual directed real-to-real double-edge occurrences, not to
atom-wide labels. Remote references are ranked in that occurrence tree; unresolved active
bonds stop a dependency. The Rule 3-only route does not supply general Rules 4/5 at remote
alkenes. Its raw geometry and target noninterference proofs characterize the named procedure.
The donor-aware stereo route has its own domain and reflection law: ordinary E/Z is preserved,
while seqCis and seqTrans exchange.
[Donor construction](TetraStereo/Engine/RingAlkeneDonors.lean) ·
[Occurrence reader](TetraStereo/Engine/RingAlkeneAuxiliary.lean)

The earlier neutral-hydrocarbon cumulene panel did not distinguish the interior choices. A
local frontier theorem explains a sufficient reason those comparisons decide before the copies
enter; the trivalent +1 carbon removes that protection. The expanded donor reader allows a
localized +1 carbon with three single C bonds outside the selected carbon axis. This scoped
extension is not a general charged-molecule theorem. The pinned eight-geometry panel, its mirrors,
Jmol and Centres outputs, and the capped-neighbor control are separate executable evidence.
[Interior-copy criterion and comparisons](validation/ring-chronology/CumuleneInterior.lean) ·
[Pinned external replay](validation/ring-chronology/check_cumulene_interior.py)

The public planar endpoint requires a supplied plane, pilot, bridge and torsional restriction,
plus copy-invariant in-plane reference priorities. The brominated paracyclophane control gives
Sp/Rp on reflection in both Kekulé forms. Trigonal face ranks use one common molecular view.
Helicity and octahedral controls retain identified physical references/trans pairs; automatic
identification and arbitrary-coordinate polyhedral assignment remain open.
[Planar reader](TetraStereo/Engine/RingAlkeneAuxiliary.lean) ·
[Face parity](TetraStereo/Engine/RingAlkeneFaceParity.lean) ·
[Molecular core controls](validation/ring-chronology/CoreCopies.lean)

## Endpoint-rooted update after the November 30 checkpoint

The opt-in `Engine.ringAlkeneEndpointRootedBond?` now ranks each exterior ligand pair from
its own physical alkene endpoint, retaining ordinary multiple-bond expansion. It requires strict
Rule 1a ranks at both ends and returns geometric E/Z independently of preferred-name omission.
It gives Z on the saved cis geometries of both 1-octylcyclooctene and 1-decylcyclodecene. The
conservative endocyclic endpoint, diagnostic alternatives and five-reading naming projection
retain their separate behavior.
[Endpoint evaluator](TetraStereo/Engine/RingAlkeneConfiguration.lean) ·
[Source interpretation and molecular evidence](validation/ring-chronology/random-rings/cyclic-alkene-configuration/source-adjudication.md)

Custer's designated-endpoint construction supports this reading, but applying it independently to
both ends remains an explicit interpretation. The Blue Book alkene drawing and the 16 labelled
endocyclic bonds in the pinned reference suite do not settle the disputed exterior return.
Lean proves that a real return to the opposite carbon supplies distinct terminal ring-closure
and multiple-bond copies of the starting atom. For the straight-chain profiles, the ring wins at sphere `min(r, L + 1)`, where `r`
is the ring size and `L` is the number of carbons in the alkyl chain. This formula holds for
arbitrary profile lengths. Its molecular replay covers 252 fully hydrogenated graphs.
[Return theorem](TetraStereo/Engine/RingEndocyclicCoreCut.lean) ·
[Profiles and endpoint](TetraStereo/Engine/RingAlkeneConfiguration.lean)

The molecular series covers ring sizes 3–16 and chain lengths 1–18. Of the 27 saved panel
rows, 22 supplied a descriptor and five fell outside the configuration evaluator’s domain.
The new endpoint agreed with the independently rooted field on all 22, on all 95 held-out
polyene bonds, and on all 56 closure cases. Separate kernel witnesses establish the new endpoint on both disputed
cis hydrocarbons. Direct kernel reduction on the largest symmetric control exceeded its 8 GiB
scope; the earlier geometry/exchange proofs and executable checks remain separate evidence.
[Generated comparisons](validation/ring-chronology/EndpointRootedAlkylSeries.lean) ·
[Molecular witnesses](validation/ring-chronology/EndocyclicClosure.lean)

## November 30 cyclic-alkene results

For a supported endocyclic monoalkene, `Engine.ringEndocyclicBondFromRaw?` returns E/Z
when both ligand orders resolve before the comparison reaches ring closure and geometry decides.
If an order remains unresolved, the evaluator checks four ways to start the two ligand comparisons
and returns E/Z only when they agree. Small rings can give a preferred-name omission.
`ringEndocyclicAnalysisFromRaw?` exposes the four readings and any conditional graph-exchange prediction.
[Endocyclic analysis and certificates](TetraStereo/Engine/RingEndocyclicClosure.lean)

For a selected C=C, `Engine.ringAlkeneConfigurationFromRaw?` reports ring-relative cis/trans,
four root-history readings, a root multiple-bond-copy control and the naming policy. Its preferred
E/Z projection requires all five priority readings to agree when E/Z is required.
`ringAlkeneDetachedBondFromRaw?` separately returns conditional E/Z under whole-bond detachment.
The general remote-stability theorem derives unchanged detached ligand tables from unchanged
exterior graph components. Selecting that convention on this basis still assumes remote stability
is the appropriate chemical requirement; normative source interpretation remains open.
[Configuration report](TetraStereo/Engine/RingAlkeneConfiguration.lean) ·
[Detachment and locality](TetraStereo/Engine/RingAlkeneLocality.lean)

The difference is observable: the saved cis 1-decylcyclodec-1-ene gives E with the whole C=C as
core and Z with independent starts. The occurrence-tree theorem identifies exactly when a
nonterminal return to the other alkene carbon separates entered and fresh exploration. Published
geometries, controlled remote substitutions and finite software comparisons test these definitions;
they do not establish universal chemical correctness or make the alternatives interchangeable.
[Core-cut theorem](TetraStereo/Engine/RingEndocyclicCoreCut.lean) ·
[Cyclic-alkene evidence and source adjudication](validation/ring-chronology/random-rings/cyclic-alkene-configuration/README.md)

The selected-bond configuration route accepts fully written neutral monocyclic carbon rings
with noncumulated double bonds, with saturated oxygen and monovalent halogens allowed outside
the ring. It checks the selected edge, cycle and valences. Its ring-relative geometry survives a
priority disagreement or naming omission; unusable geometry leaves the observations empty.
This route is distinct from the monoalkene atom report and the separating exocyclic bond reader.
The ordinary endocyclic endpoint retains its narrower monocyclic monoalkene domain.
[Live aliases](TetraStereo/Engine/PublicAPI.lean)

The saved source panel includes nine alkene descriptors in three published drawings. The
same-coordinate interventions distinguish five explicit exploration conventions. A general
implementation-equivalence theorem for the independent detached construction and the separate
production calculation on all supported polyenes remains open. Earlier fixture counts and
software agreements below retain their dated scope.
[Source drawings and intervention controls](validation/ring-chronology/random-rings/cyclic-alkene-configuration/source-adjudication.md) ·
[Closure-history replay](validation/ring-chronology/random-rings/endocyclic-closure/README.md)

## November 29 monoalkene and axis results

A separate live endpoint now extends selected tetrahedral requests to fully written neutral
C/H monoalkenes: `Engine.ringMolecularReportWithMonoalkenesFromRaw?`. The existing
`ringMolecularReportFromRaw?` retains its single-bond hydrogen-consensus route. The extended
endpoint uses that same route on all-single-bond inputs; a written double bond selects its
restricted monoalkene calculation. `Engine.ringExocyclicBondFromRaw?` separately reads the
supported exocyclic bond itself, including E/Z or seqCis/seqTrans outcomes and witnessed refusals.
[Live APIs and scope](TetraStereo/Engine/PublicAPI.lean) ·
[Evaluator and route theorem](TetraStereo/Engine/RingMonoalkeneReport.lean)

On the specified bicyclo[3.1.0]hex-2-ene graph, Lean proves the atom report for every coordinate
table and request list. The drawing gives the Blue Book’s 1S,5R and its reflection gives 1R,5S.
For every coordinate table, separate theorems cover the exocyclic bond on VS214 and VS246
and the requested atoms on each graph (zero-based IDs 5 and 11 on VS214, and 5 on VS246).
For a recognized two-ring family, bond and atom readings share configuration: Z,r,r or E,s,s.
A single ring end instead gives seqCis,R or seqTrans,S, exchanged by reflection.
[Molecular Rule 1b example](TetraStereo/Examples/BlueBookBicyclohexene.lean) ·
[Exocyclic molecular reports](TetraStereo/Examples/ExocyclicRingReports.lean)

The new axis-cut theorem proves locality of exterior ligands at a checked separating bond,
including ring duplicates at arbitrary depth. Recognized paired attachments have their own
occurrence-specific Rule 4b/5 certificates. These results do not cover all stereochemical ties,
endocyclic double bonds or general multiple-bond chemistry. Finite differential replays and
constitutional sweeps are separate evidence from these kernel theorems.
[Axis locality](TetraStereo/Engine/RingAxisCut.lean) ·
[Paired auxiliary readings](TetraStereo/Engine/RingPairedAxis.lean) ·
[Replay cases and limits](validation/ring-chronology/random-rings/README.md)

The monoalkene branch requires one double bond, single bonds elsewhere, fully written
valence-satisfied neutral nonaromatic C/H atoms and no isotope masses. Complete constitutional
keys certify strict tetrahedral orders. Recognized symmetric ring ends use their separate
stereochemical calculation; unresolved requested atoms give outer `none`. Completed atom refusals
remain rows inside a successful report. Bond refusal is `some (.refused .notStereogenic)`, while unsupported,
missing or inconsistent geometric readings give outer `none`.

The constitutional bond route checks that removing the C=C separates the graph and that at least
one end lies on a ring. It compares the physical exterior ligands using complete keys and checks
four projected side products. The axis-cut locality theorem has no size bound. For paired CHMe
attachments, the recognized connecting chain is a nonempty palindrome of CH₂/CMe₂ groups.
The certificates retain the actual near frames and far-occurrence checks. A physical atom's own
letter need not be the auxiliary letter it supplies at this axis.
[Paired attachment certificate](TetraStereo/Engine/RingPairedAxis.lean) ·
[Occurrence witnesses](validation/ring-chronology/MatchedBranchWitness.lean)

The stored 105-case axis replay and the 3,372-attachment constitutional sweep are finite executable
checks. The latter separates 2,758 cases by Rule 1a and finds 614 constitutional ties with graph
exchanges; it does not prove universal stereochemical equivalence. Endocyclic alkene and alcohol
controls remain undetermined by the hydrocarbon exocyclic endpoint.
[Fixtures, commands and coverage](validation/ring-chronology/random-rings/README.md)

## November 27 graph and family results

The latest ring proofs connect more of the public report directly to graph paths and geometry.
On arbitrary admitted single-bond graphs, molecular histories reconstruct constitutional priorities,
including parent-facing edges and closures. Given a ready frozen publication table, the graph
also reconstructs signed donor inventories at every sphere with multiplicities. The table remains
an input to this general result: independently deriving every auxiliary hand from coordinates
on arbitrary graphs is still open.
[Deep constitutional comparisons](TetraStereo/Examples/RingDeepHistoryComparison.lean) ·
[Graph inventory theorem](TetraStereo/Engine/RingGraphHistoryInventory.lean)

On fully written cyclohexane-1,4-diol, the two substituted carbon frames determine the raw
report for any requested atom list on admitted coordinates. Rule 5 distinguishes the two
otherwise tied paths around the ring. [Diol report theorem](TetraStereo/Examples/AntipodalCyclohexaneReport.lean#L137)

For specified graphs, stronger whole-report theorems derive the actual public API from oriented
volumes at every admitted coordinate table and for every request list. They include the
25-atom paired-cyclopropyl scaffold, the 41-atom cross-parent scaffold, fully hydrogenated decalin,
and hexachlorocyclohexane. These are graph-specific results with explicit admission hypotheses.
[Paired cyclopropyl report](TetraStereo/Examples/PairedCyclopropylPublic.lean) ·
[Cross-parent all-atom report](TetraStereo/Examples/CrossParentAllAtoms.lean) ·
[Decalin report](TetraStereo/Examples/DecalinPublicReport.lean) ·
[Hexachlorocyclohexane report](TetraStereo/Examples/HexachlorocyclohexanePublicReport.lean)

On the paired-cyclopropyl graph, seven signed volumes determine the complete raw report:
six donor carbons return their hands and the other 18 peripheral atoms refuse. Of 64 ordered
donor-triple pairs, Rule 4b decides 48; eight complementary pairs give lowercase through Rule 5;
eight identical pairs refuse. All 128 donor-triple/central-hand combinations have admitted rational
coordinate realizations. On this scaffold refusal is equivalent to a hand-preserving arm exchange.
That equivalence is not universal: the cross-parent scaffold has 16 refusals without such an exchange.
[Realizations](TetraStereo/Examples/PairedCyclopropylRealizations.lean) ·
[Exchange classification](TetraStereo/Examples/PairedCyclopropylExchangeClass.lean) ·
[Cross-parent exchange limits](TetraStereo/Examples/CrossParentExchange.lean)

On the cross-parent scaffold all 256 donor patterns have admitted coordinates. The public root
counts are 70 refusals, 76 R, 76 S, 17 r and 17 s with its fixed central frame. For decalin,
two junction volumes determine every row: equal signs give r/r at the junctions, opposite signs
s/s; the other 26 atoms refuse. On hexachlorocyclohexane, six volumes determine all rows and the
seven published achiral examples' 42 letters and casing are checked. These classifications belong
to their specified graphs and coordinate conventions.
[Cross-parent patterns](TetraStereo/Examples/CrossParentFaces.lean) ·
[Decalin geometry](TetraStereo/Examples/DecalinFrames.lean) ·
[Published hexachlorocyclohexanes](TetraStereo/Examples/BlueBookHexachlorocyclohexaneSeries.lean)

The pinned raw replay gives R/S at C36 of 106-atom VS242 and C27 of 94-atom VS262.
These published structures are acyclic. At VS242 the fifth Rule 5 bit decides after Rule 4b ties.
At VS262, graph decisions settle 24 of 28 scheduled auxiliary sites; four use stereo fallback.
These are executable queries through implementations proved equal to the public raw API, rather
than universal kernel theorems for those molecular families.
[Raw queries](validation/ring-chronology/VS242PublicReport.lean) ·
[VS242 reference words](validation/ring-chronology/check_vs242_cross_band.py) ·
[VS262 coordinate check](validation/ring-chronology/hanson_figure8_sdf.py)

## Established connections

- **Public engine:** [`accumulatedReferencesRegenerated`](TetraStereo/Engine/LocalizedChemicalRingPublic.lean)
  executes the cached evaluator and equals the prepared report, preserving refusal entries.
  It is an opt-in profile; the default evaluator is unchanged. The
  [physical admission bridge](TetraStereo/Engine/LocalizedChemicalRingPhysicalCertificate.lean)
  can derive the required calibration evidence when its coordinate checks pass.
- **Independent source and actual report:** the
  [source-model construction](TetraStereo/OneCenter/LocalizedChemicalRingJointPreparedSourceModel.lean)
  and [existence package](TetraStereo/OneCenter/LocalizedChemicalRingJointPreparedSourceModelExistence.lean)
  establish a unique independent accumulated-reference profile agreeing with the actual
  detected-centre report, including refusals.
- **All-root cancellation:** the
  [all-root cancellation/report package](TetraStereo/OneCenter/LocalizedChemicalRingAllRootCancellationReport.lean)
  proves cancellation equality with the actual consensus/step at every final root, including
  two-pair outcomes. The [selected-resolution proof](TetraStereo/OneCenter/LocalizedChemicalRingJointPreparedRootSelectedResolution.lean)
  discharges the earlier resolution premises.
- **Concrete exact result:** the
  [DoubleC3 physical report](TetraStereo/OneCenter/LocalizedChemicalRingJointPreparedDoubleC3PhysicalReport.lean)
  derives auxiliary `R`/`S`, exact final lowercase `s`, and actual report membership. Its
  [source model](TetraStereo/OneCenter/LocalizedChemicalRingJointPreparedDoubleC3SourceModel.lean)
  has an inhabited unique value.
- **Physical classification:** root-key equality has an independent
  [physical-transport characterization](TetraStereo/OneCenter/LocalizedChemicalRingRootPhysicalKeyClasses.lean).
  [Transitive roots](TetraStereo/OneCenter/LocalizedChemicalRingRootTransitiveReport.lean)
  and [nontransitive roots with at most one moving class](TetraStereo/OneCenter/LocalizedChemicalRingRootSingleMovingClass.lean)
  have exact report-level success/refusal criteria. The
  [two-moving-pairs theorem](TetraStereo/OneCenter/LocalizedChemicalRingRootTwoMovingPairs.lean)
  localizes nontransitive refusals without odd symmetry to two moving pairs.
- **Exact two-pair entries:** the [pairing parity theorem](TetraStereo/OneCenter/LocalizedChemicalRingPairingParity.lean)
  identifies the parity of a four-ligand priority order with its action on the three pairings.
  [`report_iff_pairingDescriptor`](TetraStereo/OneCenter/LocalizedChemicalRingTwoPairReport.lean#L230)
  then gives the exact two-pair report entry, including refusal, absolute letter and casing.
  Its criterion reads independently specified contextual source priorities on both geometries;
  no fallback output, desired descriptor or successful promotion is supplied as an assumption.
  Without odd boundary symmetry, success requires matching promotion parities between the two
  classes on both geometries. After success, a parity change under reflection gives lowercase;
  unchanged parity gives uppercase. The calibrated original frame supplies the absolute letter
  together with the original priority parity. Odd-boundary roots refuse.
- **All-root outcomes:** [`existsUnique_allRoot_outcomes`](TetraStereo/OneCenter/LocalizedChemicalRingTwoPairReport.lean#L353)
  combines transitive, single-moving-class and two-pair cases into exact success/refusal criteria
  at every detected root, using one unique source profile. The root frames and source model are
  derived. This is an outcome classification for the named procedure; it does not yet supply
  the complete chemical interpretation of successful letters and casing in every class.

## Domain and remaining work

The generic ring results concern finite inputs with single bonds and constant formal charge,
raw/certified structure agreement, stereochemical admissibility and localized covalent support.
Rings and stereochemically dependent non-root centres are allowed. Physical results additionally
require calibrated coordinates/configuration at every detected centre. Structural admission
alone does not establish this calibration. Auxiliary cancellation statements retain their stated
tied-branch scope; each linked declaration gives its exact hypotheses.

The [exact public certificate](TetraStereo/Engine/LocalizedChemicalRingExactCertificate.lean)
now supplies source-priority letters, casing and refusal criteria at every detected root under
the stated domain hypotheses. This closes the earlier public-interface integration gap. The
[chronology certificate](TetraStereo/Engine/LocalizedChemicalRingChronologyCertificate.lean)
connects frozen disagreements to changed downstream auxiliary readings.

Independent chemical fidelity remains open: contextual reference lifetime, regeneration,
publication schedules and recursive priority meanings must be justified against the intended
chemical procedure. Exactness for the named source model does not establish normative adoption.

The [grouped comparison machinery](TetraStereo/Engine/RingGroupedStereo.lean) builds stage-specific
molecular profiles. The [comparison agreement interface](TetraStereo/Engine/RingComparisonAgreement.lean)
relates independently derived two-geometry comparisons and auxiliary values to source observations.
Its coverage and agreement hypotheses remain explicit; universal comparison coverage is not claimed.

For the grouped frozen-auxiliary procedure, Lean derives a unique result at every simple
bonded path and a unique report for every requested atom list on admitted coordinates. The
existence and uniqueness proofs pass a transitive dependency check against twelve declarations
for the global evaluator and its agreement theorems. A separate theorem connects that derivation
to the grouped output. [Graph report](TetraStereo/Engine/RingGraphReport.lean) ·
[Dependency check](validation/ring-chronology/GraphDerivationIndependence.lean)

The [two-stage sphere procedure](TetraStereo/Engine/RingSphereQueue.lean) first tries a strict
constitutional ranking, then uses a fresh occurrence-addressed auxiliary store for each root.
It publishes an entire sphere together, from farthest to nearest, including completed refusals.
Its whole-report equality theorem covers every requested atom list on admitted coordinates.
Auxiliary descriptors stay fixed during each Rule 6 trial; a different original root receives
its own assignments.

The [rebuilt stereo evaluator](TetraStereo/Engine/RingRebuiltStereo.lean) now uses zero mass for
ring duplicates at the original root, every queued centre and every stereo sibling sort,
including marked trials. Shallow and deep sorting preserve occurrence identities, reference
path order and selected hands. On ready stores its deciding rule and signed score agree on
both geometries; on admitted coordinates its entire recursive state and requested report equal
the grouped procedure. Repeated requests, lowercase assignments and completed refusals are
included. The [occurrence controls](validation/ring-chronology/OccurrenceStereo.lean) and
[carbon-13 closure control](validation/ring-chronology/Rule2RealMass.lean) exercise these boundaries.

The [Rule 4b selector](TetraStereo/Engine/RingReferenceVotes.lean) chooses the closest occupied
sphere and greatest eligible rank path, retaining each child's rank and inherited parent rank.
It counts all eligible R/S occurrences across parent groups. Empty populations supply no hand,
nonempty balanced populations both, and strict majorities one. In the
[48-atom ring](validation/ring-chronology/ReferenceVoteRing.lean), SSS, RRS and RRS give S by five
to four; majority-per-parent would give R. The rebuilt and grouped evaluators select S and R
on reflection. The [21-atom unequal-rank control](validation/ring-chronology/ReferenceSelectionCut.lean)
selects a senior S occurrence over two junior R occurrences.

The [neutral-word theorem](TetraStereo/Engine/RingNeutralPromotion.lean) preserves complete
Rule 4c row boundaries when all Rule 6 bits are zero. The
[cut certificate](TetraStereo/Engine/RingPromotionCut.lean) derives refusal on both geometries
from ordinary ties, at least three eligible marks, at most two returning arms and marked-atom
locality. Its checker reads molecular identifiers and returning-arm flags; it need not run
marked trials. At an original root, Lean now derives the return-arm bound and locality from the molecular graph.
A path between two neighbors that avoids the root yields a closure down each arm. With fewer
than three origin-zero duplicate occurrences, the evaluator can use ordinary orientation and casing
and skip promotion. A remaining tie gives a completed refusal. At three or more duplicates the
evaluator uses the grouped procedure. The theorem covers each requested atom on admitted coordinates.
Auxiliary occurrences keep their frozen evaluation. [Path proof](TetraStereo/Engine/RingRootReturnPath.lean) ·
[Count-based publication theorem](TetraStereo/Engine/RingRootReturn.lean) ·
[Molecular controls](validation/ring-chronology/RootReturns.lean)

## Full-path graph derivation and recursive report

The earlier occurrence and rebuilt comparators agree with the grouped evaluator, including its
parent-by-parent Rule 4b traversal. That equality is not a derivation of all grouped scores from
Hanson et al. In the [41-atom cross-parent witness](validation/ring-chronology/Rule4bCrossParent.lean),
both procedures read the same eight frozen geometric auxiliaries. Grouped concatenation gives
words 1100 and 1010 and assigns R/S at the root. Full-path whole-sphere ordering gives 1100
for both arms under either reference and ultimately refuses. The pinned Jmol default replay
also refuses on this input. [Shared molecular file](validation/ring-chronology/Rule4bCrossParent.mol) ·
[Jmol control](validation/ring-chronology/Rule4bCrossParent.spt)

[Full-path graph derivations](TetraStereo/Engine/RingFullPathPairs.lean) expand the entire next
sphere before sorting complete path keys. Every legal ordering of equal-key visits emits the
same reference word, including visits with different parents. The frozen-score theorem obtains
references and words from the actual grouped frozen store under its through-4a tie hypotheses.
[Path-rank transport](TetraStereo/Engine/RingPathRankTransport.lean) relates molecular priority
keys to local sibling-rank characters; this is a representation theorem for the shared priorities.

The separate [full-path publication](TetraStereo/Engine/RingFullPathPublication.lean) uses its own
recursive frozen store. `reachable_fourB` derives Hanson's best-of-four-word contest for every
pair on either geometry; it decides only after earlier rules tie. `reachable_frame` supplies
both geometries' four ordinary keys, signed fixed-reference Rule 5 comparisons, complete eligible
trial lists and coordinate readings, and the result of cancelling the two vote populations.
`molecular_iff` equates each computed result with a finite molecular derivation that recursively
justifies its visible deeper assignments without referring to the publication table. A separate
induction proves completion at every site on admitted coordinates.

The underlying [full-path report](TetraStereo/Engine/RingFullPathReport.lean) remains a
separate source interface. The public aliases now select
[`RingHydrogenReport`](TetraStereo/Engine/RingHydrogenReport.lean), through the prepared chemical
report and its selected pyramidal inventory. It completes ordinary hydrogens and requires the
same whole requested report on every admitted orientation of unplaced P–H bonds. Its
`fromRaw_graph_iff` and `fromRaw_population_iff` characterize every reading by recursive molecular
source derivations. `fromRaw_domain_iff` makes admission of every placement and agreement between
their derivations explicit. Invalid IDs or coordinates, failed placement admission and competing
reports give outer `none`; an agreed refusal remains a row in a successful report. Requests retain
order and duplicates. Hydrogen-complete admitted inputs with valid IDs and the stated coordinate
hypotheses have a unique report. [Public aliases](TetraStereo/Engine/PublicAPI.lean) ·
[Placement domain](TetraStereo/Engine/RingHydrogenReportDomain.lean)

On the public recursive store, the reference-population and full-path four-list procedures agree
for every valid pair tied through Rule 4a, including balanced and empty populations. Ordinary-key
ties are characterized by through-4c root priorities and unordered signed priority-path inventories
at every distance. The integrated inventory evaluator also reconstructs strict priorities and the
whole raw report. These results use the same preceding-rule priorities, hands and promotion policy;
they are not independent chemical approval. [Population theorem](TetraStereo/Engine/RingPopulationReport.lean) ·
[Ordinary inventory](TetraStereo/Engine/RingOrdinaryLigandInventory.lean) ·
[Inventory evaluator](TetraStereo/Engine/RingStereoInventoryReport.lean)

## Repaired chemical controls and remaining Rule 1b question

The earlier mixed explicit/implied hydrogen and pyramidal phosphorus counterexamples exposed
failures of the superseded public profile. The current public API refuses at the substituted
carbon of 1-bromo-1-fluorocyclopropane across the tested hydrogen spellings. On the oxirane bearing
mirror-related P(F)(Cl) arms it returns carbon s/s and phosphorus R/S then S/R. The strict
`--require-conformance` control checks these expected results. This repairs those witnesses;
it does not prove completeness of the new profile.
[Chemical replay](validation/ring-chronology/LocalRuleCoverage.lean) ·
[Phosphorus geometry](validation/ring-chronology/PyramidalPhosphaneOxirane.mol)

The selected pyramidal inventory includes neutral, nonaromatic three-coordinate P/As/Sb and
structurally selected bridgehead or N-alkyl oxaziridine nitrogen after hydrogen materialization.
The same selector supplies roots and auxiliary occurrences. Molecular path theorems characterize
recognized oxaziridine readings, including flat refusals and different hands at distinct addresses.
These structural tests do not establish an exhaustive chemical stability inventory.
[Selector](TetraStereo/Engine/RingPyramidalPublication.lean) ·
[Oxaziridine auxiliary theorem](TetraStereo/Engine/RingOxaziridineAuxiliaryReport.lean)

Lean settles the Rule 2 mass question for every admitted pair of ligand directions. Rebuilding
the branch priorities with zero mass at each ring duplicate preserves all three outcomes of
the constitutional comparison, including a tie. The open Rule 1b question concerns which atom
supplies the origin for measuring a duplicate's distance when an auxiliary is evaluated.
[All-ligand comparison theorem](TetraStereo/Engine/RingLigandTreeComparison.lean#L175)

A hydrogen-complete 13-atom spiro graph gives opposite final descriptors under two duplicate-origin
distance conventions. The public raw API measures from the original root and gives R/S. The
alternative active-focus evaluator gives S/R. Four auxiliary hands change; one carbon-arm priority
exchange reverses the root. Pinned Centres reproduces this policy-dependent reversal, and Jmol
agrees with the public convention on the supplied synthetic coordinates. Which convention the
chemical sources prescribe for rerooted auxiliaries remains open.
[Molecular raw replay and trace](validation/ring-chronology/OriginMetricSpiro.lean) ·
[Shared geometry](validation/ring-chronology/OriginMetricSpiro.mol) ·
[Centres replay](validation/ring-chronology/CentresOriginMetricSpiro.java) ·
[Jmol replay](validation/ring-chronology/OriginMetricSpiro.spt)

For this spiro graph, the store comparison covers all 4,096 choices of distance convention at
its 12 eligible auxiliary occurrences. On the supplied geometry the root becomes S exactly
when the convention switches to active-focus distance on path `0–1–3`, on `0–5–7`, or on both.
Otherwise it stays R. These path identifiers are zero-based.
[Molecular support check](validation/ring-chronology/OriginMetricSpiro.lean#L102) ·
[Proof for the unselected occurrences](TetraStereo/Engine/RingMetricChoiceRobustness.lean)

VS279 offers a source question at a specific auxiliary. On the path C-10–C-9–C-8, Lean finds
S at C-8 using construction-root distances and a constitutional tie using active-focus
distances. Both conventions preserve the published final s at C-10. The Blue Book diagram
leaves this occurrence of C-8 unlabelled. An independent assignment for the occurrence would
discriminate between the readings. [Lean control](validation/ring-chronology/OriginVS279.lean) ·
[Blue Book P-93.6, example 1](https://iupac.qmul.ac.uk/BlueBook/P9.html#9306)

Lean proves equality of the two stores and raw reports under explicit graph conditions, including
when deleting one edge leaves a forest. A stronger order criterion checks actual closure-origin
pairs at eligible auxiliary foci. Failure of a sufficient criterion alone does not imply a changed
report. Any actual raw disagreement reaches an auxiliary with identical incoming stores and a
changed local publication whose policy switch changes the root on rerun.
[Metric domain](TetraStereo/Engine/RingOriginMetricReport.lean) ·
[Graph criterion](TetraStereo/Engine/RingOriginOrderGraph.lean) ·
[Single-occurrence witness](TetraStereo/Engine/RingOriginCausal.lean)

VS084 separates auxiliary disagreement from final-output disagreement. With published one-based
atom numbers, the fixture observes R versus S at path 4–5–6–7–1–2–3 in batch 4 below root 4,
and both evaluators give S at root 4 and R on reflection. The sphere lists retain the disagreement
at every subsequent batch because equality at a later batch implies equality at each earlier
boundary. Root 1 has complete store agreement. For any tetrahedral requested root with a strict
constitutional decision, `strict_root_cells` proves that both evaluators return the same root
cell. The remaining question is which auxiliary differences affect a constitutionally tied root.
[VS084 fixture](validation/ring-chronology/OriginTwinVS084.lean) ·
[Kernel theorem](TetraStereo/Engine/RingOriginTwinStore.lean)

A separate Python screen of 480 requests found the strict auxiliary reversal pattern in 116,
including 17 requests with published root labels. Those counts describe auxiliary disagreements.
The executable Lean replay above checks VS084. [Hanson et al. validation corpus](https://doi.org/10.1021/acs.jcim.8b00324)

Independent chemical justification of internal-edge priorities, rule applicability, reference
lifetime, promotion decisions, broader centre/domain coverage and external source review remains
open. No universal CIP theorem or chemical completion is claimed for the current public profile.

## Runtime and coordinate controls

The separate [Centres API](TetraStereo/Engine/CentresRing.lean) runs the pinned 2018 release and
checks its chronological report. Molecular and mirror APIs strengthen this with independent
comparison/publication derivations and spatial casing. The
[fluorospiro counterexample](TetraStereo/Examples/CentresRingSpiroCasing.lean) demonstrates `S`/`s`
under atom renumbering and a lowercase reflection conflict. The
[comparison witness](TetraStereo/Examples/RingSourceComparisonAgreement.lean) independently
checks the affected molecular comparisons and publications. The published dioxaspiro input is a
separate annotated coordinate control, supported by the
[source checker](TetraStereo/Engine/CentresSpiroSource.lean). Configured-centre inventories are part
of the input: changing them can change auxiliary availability.

The [frozen evaluator](TetraStereo/Engine/LocalizedChemicalRingFrozenExecution.lean) is a matched
control for auxiliary regeneration, not a claim of equivalence with the pinned release.
See [setup and entry points](docs/ring-evaluator.md) for executable and offline routes, receipt
limitations and the distinction between structural and coordinate admission.

Bond-record order is a separate graph invariant.
[`RingBondRecordOrder`](TetraStereo/Engine/RingBondRecordOrder.lean) now proves literal equality
of the public raw response under bond-list permutations through implicit hydrogen placement and
consensus, including malformed input and invalid IDs. For independently admitted presentations,
its physical graph/coordinate hypotheses also permit different stored neighbor orders. The older
grouped/cached invariance results remain scoped to those procedures. The
[single-bond VS300 derivative certificate](validation/ring-chronology/VS300SingleAdmission.lean)
establishes equality across its four presentations without an absolute target descriptor.
Published VS300 has multiple bonds and lies outside this ring proof domain.

The [Jmol diagnostic controls](validation/ring-chronology/check_vs300_bond_order.py) isolate a
release-specific auxiliary return/reread defect: unchanged numbered atoms, coordinates and bonds
can give full-mode C61 results r, absence or s when bond records exchange places. A constructed
single-bond derivative reproduces the defect and is admitted by Lean; it has no published target
descriptor or stability claim. Selective source interventions and
[Figure 14/cubane controls](validation/ring-chronology/check_figure14_regeneration.py) distinguish
auxiliary assignment from optional reassignment. These measurements neither prove universal
Jmol correspondence nor justify retrying every baseline refusal in full mode.

## Verification boundary

The December 3–4 successor evidence records focused bounded checks and saved molecular replays
for the constitutional, mixed-policy, oxime and root-reconstruction developments above.
The latest mancude and nonmancude checkpoints use the predecessor development caches and
3 GiB process-tree limits with swap disabled. General theorems and finite molecular replay
have distinct scopes. This documentation update performs static inspection and link checks;
it does not rerun Lean, replay the whole corpus or establish a clean public build.


On December 3 the bounded check selected the public API and the all-order descriptor
theorem. A fresh import checked the equality using the public API alias. A separate kernel
reduction covers order zero. The molecular replay tests the two physical donor frames,
both parities, the winning arms and the resulting descriptor over 50 selections. It
also checks arm agreement at selected larger orders through 32 (503 atoms).
[Order-zero certificate](validation/ring-chronology/CumuleneRingEndCertificates.lean) ·
[End-to-end replay](validation/ring-chronology/CumuleneRingEndRank.lean)

The December 2 family update checked the combined dependency closure of the public API and
the family’s sorted-tree theorem using the existing development cache. The exported
sorted-tree file also passed direct elaboration, and a fresh import passed twelve
kernel-only assertions for transport, descriptor interactions and reconstruction. The
complete-tree replay compared 8,624 donor branches across 539 bond selections. The pinned
Centres 1.0 replay reproduced 12 planar primary labels with no diagnostics and 12 axial
primary labels with 24 expected auxiliary focus diagnostics. Those diagnostics limit what
the axial replay establishes about auxiliary assignments.
[Tree replay](validation/ring-chronology/CumuleneRingTrees.lean) ·
[External reader and diagnostic checks](validation/ring-chronology/check_cumulene_ring_family.py)

On December 2 the bounded helper built the public API using its selected dependency closure
and the existing development cache. The public API build, new molecular proof and core-copy controls
ran under 6 GiB. Broader fixture replays ran serially with swap disabled and individual
limits of 6 or 10 GiB. Ten kernel-only guards on a fresh public API import
covered the molecular sensitivity criterion, its certificate, core-copy projection and the
direction, face and reflection laws. The triene driver separately exercises the executable
auditor on eight coordinate tables and their mirrors. Four readings exposed a decisive bond,
six were invariant and six had no baseline descriptor. The policy interaction and strict-axis
controls have kernel proofs. The pinned external replay returned all 32 expected Centres
readings with empty diagnostic output and reproduced all 16 Jmol readings.
[Triene driver](validation/ring-chronology/CumuleneInterior.lean) ·
[Strict-axis control](validation/ring-chronology/CoreCopies.lean) ·
[External replay](validation/ring-chronology/check_cumulene_interior.py)

For the endpoint-rooted update, a focused check imported the public API and passed four
kernel-only assertions covering the return along a simple path, the two terminal copies,
endpoint exchange and the first differing sphere. Lean also checked the complete exported
closure witness file, including its 15 kernel-only assertions and the direct octyl and decyl
E/Z readings. The generated series and the three saved panels replayed under the same
6 GiB process-tree limit with swap disabled. The three changed engine files match the
development sources byte for byte. [Proofs and replay inputs](validation/ring-chronology/random-rings/README.md#endpoint-rooted-cross-checks)

On November 30 the focused Lean plan passed for the public API and the two earlier
monoalkene example modules. The four new exported molecular proof files passed all 28
kernel-only assertions. A joint import also passed the ten November 29 assertions.
The checks used the development dependency cache under a 6 GiB process-tree limit with
swap disabled. The five new engine modules and both modified engine modules matched the
development source byte for byte.

The 55-molecule endocyclic panel contains 55 bond and 153 atom requests. Pinned Jmol
and RDKit each reproduced the stored original/mirror table. On 32 generated polyenes,
RDKit reproduced all 95 ring geometries and fresh-start CIP labels. On a separate
56-record closure panel, reversing only the written C=C endpoints changed 26 RDKit
readings and zero Jmol readings. The four-history diagnostic classified 18 records as
invariant, 12 with a conditional exchange prediction, and 26 as sensitive without
an exchange certificate. The [replay guide](validation/ring-chronology/random-rings/README.md)
gives the inputs, versions and comparison commands.

The pinned 300-record source screen found 16 explicitly labelled individual endocyclic
double bonds across ten records. Each priority decision occurs before a ligand returns
to the opposite alkene carbon. The octylcyclooctene name collision was independently
replayed against the full PubChem record and OPSIN 2.10.0.
[Source evidence and interpretation](validation/ring-chronology/random-rings/cyclic-alkene-configuration/source-adjudication.md)

On November 29 the focused development build recompiled the bicyclohexene proof against the
current atom-row evaluator. A joint import checked ten kernel-only assertions covering axis
locality, Rule 5, bond reflection, strict references, the single-bond route, a constitutional
hand result and molecular reports. The source export contains 4,753 maintained modules and
the umbrella. Lean checks ran serially under a 6 GiB process-tree limit with swap disabled.

On 105 saved graphs, the public Lean driver and pinned Jmol each reproduced all 537 stored
original/mirror result pairs (432 atom requests and 105 bond requests). Lean also reproduced
25 domain and geometry controls, the 3,372 constitutional comparisons, and the five selected
monoalkene SDF examples. The SDF replay checks VS214 and VS246 under eight combinations of
coordinates and numbering, plus refusal on flat coordinates.
[Reproducible fixtures](validation/ring-chronology/random-rings/README.md) ·
[SDF replay driver](validation/ring-chronology/VS242PublicReport.lean)

For the November 27 update, the source export reproduced 4,745 maintained Lean modules and
the original umbrella. A focused audit against the cached development compilation passed
eleven kernel-only assertions, including the graph donor inventory, full raw report
equalities and hexachlorocyclohexane example theorems. Lean ran serially under a 6 GiB
process-tree limit with swap disabled.

The [decalin replay](validation/ring-chronology/check_decalin_rule5.py) reproduced *s,s*
at both cis junctions and *r,r* at both trans junctions on the original and reflected
geometries. The [paired-cyclopropyl Jmol replay](validation/ring-chronology/check_paired_cyclopropyl_donors.py)
checked the 64 donor patterns and their mirrors. Across those 128 root readings it returned
48 R, 48 S, eight r, eight s and 16 unassigned.

The exported [raw query driver](validation/ring-chronology/VS242PublicReport.lean) gave R
at VS242 C36 and VS262 C27, and S on each reflection. Both inputs are acyclic controls for the
shared evaluator. Separately, the [fused-ring Jmol replay](validation/ring-chronology/check_fused_jmol.py)
confirmed the expected readings at all 128 roots and 768 specified auxiliary occurrences.

The earlier preserved original-source checkpoints cover **74 distinct source files and 422
kernel guards**. The subsequent two-module checkpoint adds **eight kernel-only guards** for pairing
parity, exact two-pair entries and exhaustive root outcomes. The two public source files are
byte-identical to those accepted source snapshots; review verified the current and frozen source
and compiled-artifact hashes and the saved successful bounded-build receipts.

For the 23 November update, a focused Lean check against the development artifacts passed
the kernel-only assertions for the rebuilt signature, the full report, the molecular Rule 4b
selector and the conditional Rule 6 refusal. The public export was checked for module coverage
and reproducibility. A clean-checkout compilation of the public package remains unverified.

For the [November 25 source checkpoint](https://github.com/graviterra/stereolib/commit/febab3b4de8864518467311c21c23cd4774508a8),
the export reproduced all 4,617 maintained modules. The [strict chemical controls](validation/ring-chronology/LocalRuleCoverage.lean)
and [VS084 replay](validation/ring-chronology/OriginTwinVS084.lean) passed using the exported
fixtures and the existing development compilation. The focused Lean replays ran serially with
a 6 GiB aggregate memory limit and swap disabled. Both the [Lean spiro replay](validation/ring-chronology/OriginMetricSpiro.lean)
and the pinned Java replay reproduced R/S on the supplied geometry and S/R on reflection,
in public-distance/active-distance order.
The exported receipt generator also reproduced both deep-marked Centres receipts.
[Spiro replay](validation/ring-chronology/CentresOriginMetricSpiro.java) ·
[Receipt generator](validation/ring-chronology/generate_deep_marked_source.py) ·
[GitHub source checks](https://github.com/graviterra/stereolib/actions/runs/45768097529)

## Source inventory on 31 December 2026

The [inventory](source-modules.json) lists **10,954 modules** under `TetraStereo/`.
The original umbrella brings the total to 10,955 Lean files, excluding validation drivers.
The [104 additions](docs/research-notes/README.md#which-parts-of-a-molecular-record-matter) cover molecular records, ring geometry and contact measurements.
The [Mathematics source catalogue](https://github.com/graviterra/mathematics/tree/main/formalizations/sources-2026-12-31) locates related research and shared imports.

This inventory checks source coverage. It does not certify a clean Lean build or a new chemical approval.
A universal chemical completeness theorem and full chemical approval remain open. See the [README](README.md) for
existing acyclic results, collaboration guidance and safe source checks.
