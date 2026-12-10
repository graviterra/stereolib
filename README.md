![Stereolib — machine-checked stereochemistry in Lean 4 and Mathlib. A universal theorem in progress.](assets/stereolib-banner.svg)

# Stereolib

Stereolib uses Lean 4 to study how molecular structure and geometry determine stereochemical descriptors.

## Predicting isotope placement before synthesis

**Where would you put a single ¹³C to get E or Z?** In a computed C₂₄H₄₀ cage, labelling one
methylene gives **E** at the double bond. Labelling a constitutionally equivalent methylene
gives **Z**, with all 64 atomic coordinates held fixed. Even with the isotope marked, the
two products have the same connectivity. They are diastereomers on the specified geometry.

![Exterior cycle of the cage. The two methylenes next to L₀ give E or Z depending on which one carries carbon-13.](docs/papers/data/crosslinked-alkene/balanced-sites.svg)

The four paths joining the cage junctions also make a prediction possible for other structures.
With alternating 11-bond and 3-bond paths, place the two attachments of one long path on the
same side of the double bond. A single ¹³C at successive positions 4, 5, 6 and 7 along that
path, counted from its left junction, predicts **E, Z, Z, E**. RDKit reproduced this sequence outside the original sweep.
With one-bond short paths and odd-length long paths, selecting the long-path pairing requires
at least two exterior labels, and two suffice. Synthesis and configurational lifetime of the
pictured cage remain open. [Report, coordinate file and diagram](docs/papers/crosslinked-alkene-equal-arrivals.md) · [Molecular replay](validation/ring-chronology/check_crosslinked_span_widths.py) · [Lean arithmetic proof](validation/ring-chronology/CrosslinkedSpanWidth.lean)

**When two assignments compete.** On the saved ring-cis geometry of 1-octylcyclooctene,
ranking the ligands from the carbon that bears them gives **Z**. Entering it from the other
alkene carbon gives **E**. The report identifies the deciding carbon in sphere VIII and explains
why we assign **Z** to this structure. An explicit IUPAC adjudication of this molecule remains
unverified. [Competing assignments on the same geometry](docs/papers/octylcyclooctene-root-assignment.md)

## Can a cage have a hand when every ring is unknotted?

Take a complete five-site cage and insert a sixth site along one bond. In the deposited drawing, every ring is unknotted and there are no two disjoint rings to link. With the six sites individually identified, the drawing still cannot move into its mirror while its bonds stay straight. If equally labelled sites can exchange, **none of the 24 patterns with two available labels** distinguishes the mirrors. With three available labels, **9 of 180** do.

This example comes from a complete motion test for **every simple graph on six fixed, labelled vertices**. Two drawings can move into one another exactly when they agree on the spatial-graph homology of the whole skeleton and on the ordered shape of every six-edge ring, including the hand and geometric curl of a trefoil. Bond lengths and angles may vary. The test imposes no local stereochemical constraints.

[Mirror coordinates and colouring rule](docs/papers/six-vertex-cage-colours.md) · [Proof and coordinate reader](docs/papers/six-vertex-subgraphs.md) · [Census of all 156 graph types](docs/papers/six-vertex-motion-census.md)

## When do two drawings of a ring represent the same configuration?

For a three-ring diether, **48 deposited structures give exactly 36 configurations** when all 210 bonds must stay straight and all four stereocentres must keep their hands throughout a motion. Including the reflected structures gives **46 configurations in total**, comprising six achiral forms and twenty enantiomer pairs. Thirty all-atom paths supply the missing identifications. The model allows bond lengths and angles to vary, so these paths establish equivalence without predicting a rate of interconversion.

[See how the ring ends exchange](docs/papers/straight-bond-ring-configurations.md) · [Side-chain theorem](docs/papers/tetrahedral-ring-core.md) · [Coordinates, viewer and replays](docs/papers/ring-motion-replays.md)

## How much can one E/Z assignment leave unresolved?

Two carbon rings are joined by a C=C. A ¹³C label beside each end fixes which arm has priority.
The alkene can keep its **E** assignment while the rings thread through space in different ways.
The same is true at **Z**. As the rings grow, the number of distinguishable polygonal embeddings
at either fixed descriptor has **no upper bound**.

On one C₆₄H₁₂₄ skeleton, the construction gives **at least 49 embeddings at E and 49 at Z**.
Within either group, all examples have the same canonical isomeric SMILES and full Standard InChI.
A separate calculation using GFN2-xTB parent minima and their mirrors gives **seven at each descriptor**
with the labels applied afterward. Experimental isolation and lifetimes remain open.
[Report and ring diagrams](docs/papers/alkene-whitehead-stereochemistry.md) · [Coordinates, proofs and replays](docs/papers/data/alkene-link-types/reproduction.zip)

## When two incompatible observations become the same SMILES

In a C₄₆H₇₆ cage, follow one double-bond spoke outward and a second one back.
One record says you return to the same bridgehead. The other says you reach its twin.
Both leave the third spoke and all four bridgehead configurations unspecified.
**Each observation permits 20 of the 40 complete configurations. The two sets have no member in common.**

RDKit 2025.09.6 with newer stereo perception converts the two distinct Standard InChIs to
the **same canonical SMILES**. Across all 621 observations on this cage, its ordinary conversion
preserved the full identifier in 504 cases, including all 40 fully specified configurations.
Starting from the original InChIs, our tool wrote unlabelled SMILES that preserved all 621
through an ordinary read, rewrite and re-read. Unspecified sites stayed unspecified.
[Compare the two records](docs/papers/data/alkene-theta/partial-exchange.tsv) · [Method, historical control and replay](docs/papers/partial-ring-stereochemistry.md)

## What the evaluator covers

For a restricted class of
acyclic molecules, the evaluator has a proof for its entire report, including justified
refusals. For rings, the public molecular API completes ordinary hydrogens, supplies selected pyramidal
frames and returns a report only when all admitted orientations of unplaced P–H bonds agree.
Its recursive source and presentation theorems characterize this named procedure. Independent
chemical fidelity remains open: an admitted spiro witness reverses its final carbon descriptor
when auxiliary Rule 1b distances are measured from the active focus instead of the original root.

[Ring proof status](RING_STATUS.md) · [Run or replay the ring evaluator](docs/ring-evaluator.md) ·
[Proved acyclic results](#what-is-proved) · [Collaborate](#collaborate)

## Other ring results

| Result | What the evidence establishes |
| --- | --- |
| How three alkene spokes distinguish four cage configurations | At fixed bridgehead configurations, any two circuit readings determine the third. Four computed structures realize the four allowed patterns. Two ¹³C labels let the reader recover each configuration from text. [Report, diagram and coordinate files](docs/papers/alkene-network-switching.md) |
| One stereochemical distinction across a ring of double bonds | Follow the same-side chains through every C=C. They form one circuit or two, even when individual alkene descriptors are unassigned. With one ¹³C per chain pair, an odd number of E assignments identifies one circuit. [Proof, diagram and molecular tests](docs/papers/alkene-circuit-parity.md) |
| Kekulé-invariant constitutional ranking | An opt-in reader proves the prepared graph and every observation on it unchanged under admitted matching changes. Identical pyridyl arms tie on all four drawings; isotope enrichment consistently selects the heavier arm. The construction uses the 2018 multiple-bond attachment-distance proposal. [Theorem and reader](TetraStereo/Engine/RingMancudeConstitution.lean) |
| Which mixed policies can change a result | On the supported nonmancude alkene intake, all modeled mixed real/duplicate policies give identical full keys on a fixed outward digraph. Outside it, exact outcome search and a transitive-extension decision characterize the modeled alternatives. The general root choice remains open when both ends require a ring-return comparison. [Valence theorem](TetraStereo/Engine/RingAlkeneValencePolicy.lean) · [Transitive policies](TetraStereo/Engine/RingTransitivePolicy.lean) |
| Coupled cyclic oxime | The scoped reader recovers the Blue Book methyl example's seqCis,R on supplied geometry. Profile and parity theorems retain explicit order hypotheses. [Reader](TetraStereo/Engine/RingCyclicOxime.lean) |
| Public cumulene descriptors at every family order | For every positive order `k` in the constructed ring family, the public reader gives one descriptor whenever any interior duplicate pair is retained, and another when all `k` pairs are suppressed. On the supplied geometry the change is seqTrans to seqCis at odd orders and m to p at even orders. [Public theorem](TetraStereo/Examples/CumuleneRingEndTheorem.lean) · [Donor-order replay](validation/ring-chronology/CumuleneRingEndRank.lean) |
| One interior bond can decide a cumulene descriptor | Whenever the retained-interior convention assigns a descriptor and consensus over interior choices fails, the public audit identifies one bond and two replayable choices differing only there. On the saved cyclic ethyl triene, changing bond 2–3 takes E to Z. [Molecular theorem](TetraStereo/Engine/RingAlkeneAuxiliary.lean) · [Replay](validation/ring-chronology/CumuleneInterior.lean) |
| Selected monoalkene and exocyclic reports | A separate live endpoint extends the single-bond route; molecular theorems cover specified bicyclohexene and exocyclic graphs. [Scope](TetraStereo/Engine/RingMonoalkeneReport.lean) · [Molecular reports](TetraStereo/Examples/ExocyclicRingReports.lean) |
| Whole-report cyclic family | On the 25-atom paired-cyclopropyl graph, seven oriented volumes determine every requested row. Of 64 donor-triple pairs, Rule 4b decides 48, Rule 5 decides eight complementary pairs, and eight identical pairs refuse. [Report](TetraStereo/Examples/PairedCyclopropylPublic.lean) · [Classification](TetraStereo/Examples/PairedCyclopropylComparison.lean) |
| Recursive full-path source report | On one admitted, prepared geometry, each requested atom has a unique source-derived result, including refusals and repeated requests. [Report theorem](TetraStereo/Engine/RingFullPathReport.lean) |
| Reachable Rule 4b discrepancy | The grouped root assigns R/S on a 41-atom ring while whole-sphere full-path ordering leaves it unassigned. The eight frozen auxiliary hands agree. [Molecular control](validation/ring-chronology/Rule4bCrossParent.lean) |
| Public presentation invariance | Bond-list permutations preserve the raw public request through hydrogen placement and consensus, including failure and invalid IDs. Independently admitted presentations may also vary stored neighbor order under the theorem's graph and coordinate hypotheses. [Graph theorem](TetraStereo/Engine/RingBondRecordOrder.lean) |
| A scheduled ligand comparison | When constitutional rules tie for a pair at an eligible occurrence, the grouped evaluator derives the first deciding stereochemical rule, or a tie, and its signed score on the original and reflected geometries. [Lean theorem](TetraStereo/Engine/RingGroupedStereo.lean#L323) |
| A change of deciding rule | On a 17-atom ring fixture, Rule 5 gives +2 on the original geometry and −2 on its reflection. Exchanging two coordinates makes Rule 4b decide with −1 on both. [Executable control](validation/ring-chronology/GroupedStereo.lean) |
| A 31-atom ring with frozen auxiliary labels | The grouped comparison returns the expected scores for Rules 4a, 4b, 4c and 5, and for a complete tie. A variant with constitutionally matched sibling branches checks both a Rule 4b decision and a tie. [Fixture and assertions](TetraStereo/Examples/RingRetainedUnitControl.lean) |
| Exact reports for the regenerated profile | Under the stated admission and calibration hypotheses, independently specified priorities determine the letter, casing or refusal at every detected centre for this reference policy. [Exact report certificate](TetraStereo/Engine/LocalizedChemicalRingExactCertificate.lean) |
| A limit of the pinned Centres 1.0 procedure | Renumbering two carbons changes its fluorospiro descriptor from `S` to `s`. The independent ring-pair calculation gives `S` under both numberings and `R` on reflection. [Renumbering witness](TetraStereo/Examples/CentresRingSpiroCasing.lean) · [Molecular calculation](TetraStereo/Examples/RingTwoPairFluorospiro.lean) |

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

The same alkene name can lead to opposite structures. PubChem records
`(1Z)-1-octylcyclooctene` with cis ring geometry. OPSIN 2.10.0 parses that name as trans.
Lean reproduces the competing priority readings on the cis coordinates. In the pinned
300-record validation suite, all 16 explicitly labelled individual endocyclic double bonds
resolve before either ligand path returns to the opposite alkene carbon. The new endpoint-rooted working interpretation addresses the deciding return; its normative
adoption remains open.
[Name and structure comparison](validation/ring-chronology/random-rings/cyclic-alkene-configuration/source-adjudication.md) ·
[Core-cut theorem](TetraStereo/Engine/RingEndocyclicCoreCut.lean)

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
general endocyclic stereochemical ties or general multiple-bond chemistry. The newer endocyclic interfaces described here have their own domains and policies. Finite differential replays and
constitutional sweeps are separate evidence from these kernel theorems.
[Axis locality](TetraStereo/Engine/RingAxisCut.lean) ·
[Paired auxiliary readings](TetraStereo/Engine/RingPairedAxis.lean) ·
[Replay cases and limits](validation/ring-chronology/random-rings/README.md)

The latest ring proofs connect more of the public report directly to graph paths and geometry.
On arbitrary admitted single-bond graphs, molecular histories reconstruct constitutional priorities,
including parent-facing edges and closures. Given a ready frozen publication table, the graph
also reconstructs signed donor inventories at every sphere with multiplicities. The table remains
an input to this general result: independently deriving every auxiliary hand from coordinates
on arbitrary graphs is still open.
[Deep constitutional comparisons](TetraStereo/Examples/RingDeepHistoryComparison.lean) ·
[Graph inventory theorem](TetraStereo/Engine/RingGraphHistoryInventory.lean)

For specified graphs, stronger whole-report theorems derive the actual public API from oriented
volumes at every admitted coordinate table and for every request list. They include the
25-atom paired-cyclopropyl scaffold, the 41-atom cross-parent scaffold, fully hydrogenated decalin,
and hexachlorocyclohexane. These are graph-specific results with explicit admission hypotheses.
[Paired cyclopropyl report](TetraStereo/Examples/PairedCyclopropylPublic.lean) ·
[Cross-parent all-atom report](TetraStereo/Examples/CrossParentAllAtoms.lean) ·
[Decalin report](TetraStereo/Examples/DecalinPublicReport.lean) ·
[Hexachlorocyclohexane report](TetraStereo/Examples/HexachlorocyclohexanePublicReport.lean)

The public `Engine.ringMolecularReportFromRaw?` is
[`RingHydrogenReport.fromRaw?`](TetraStereo/Engine/RingHydrogenReport.lean). It completes ordinary
hydrogens and evaluates the whole requested list over the orientations of unplaced P–H bonds.
A successful result preserves zero-based requested IDs, order, repeats and completed refusals.
Outer `none` includes invalid admission or coordinates, invalid IDs, and disagreement or failed
admission among the placement readings. A completed refusal remains `(id, none)` inside a
successful report. [Domain characterization](TetraStereo/Engine/RingHydrogenReportDomain.lean) ·
[Public aliases](TetraStereo/Engine/PublicAPI.lean)

The current procedure repairs the earlier mixed explicit/implied hydrogen cyclopropane witness
and the missing phosphorus auxiliaries in the oxirane witness. The former now refuses; the latter
returns carbon s/s and phosphorus R/S then S/R. Selected pyramidal frames include neutral
three-coordinate P, As and Sb, and structurally selected bridgehead and N-alkyl oxaziridine
nitrogen. These are scoped eligibility rules, not a universal inventory of stable centres.
[Chemical controls](validation/ring-chronology/LocalRuleCoverage.lean) ·
[Frame selector](TetraStereo/Engine/RingPyramidalPublication.lean)

The public recursion uses full-path whole-sphere Rule 4b ordering. On its ready molecular store,
the reference-population and four-list procedures give the same score for valid arms tied through
Rule 4a. A signed priority-path inventory reconstructs complete ordinary ties and strict
priorities. These results retain the evaluator's earlier priorities and auxiliary readings.
The separate grouped API keeps parent-by-parent traversal: on the 41-atom control it assigns R/S
where the public full-path report refuses, despite the same eight leaf hands.
[Population theorem](TetraStereo/Engine/RingPopulationReport.lean) ·
[Inventory report](TetraStereo/Engine/RingStereoInventoryReport.lean) ·
[Cross-parent control](validation/ring-chronology/Rule4bCrossParent.lean)

Pinned raw replays also give R/S at C36 of published VS242 and C27 of VS262 (Figure 8).
Both published structures are acyclic; they test deeper stereo comparisons admitted by this
API. VS242 first separates its competing arms at the fifth Rule 5 bit. These executable checks
are distinct from the graph-specific whole-report theorems above.
[Raw replays](validation/ring-chronology/VS242PublicReport.lean) ·
[VS242 graph and coordinate check](validation/ring-chronology/vs242_branch_words.py)

**Rule 1b after rerooting remains a chemical interpretation question.** On a hydrogen-complete
13-atom spiro graph, the public original-root distance convention gives R/S; the alternative
active-focus convention gives S/R. Four auxiliary readings change. Pinned Centres with the same
policy change reproduces the reversal; Jmol agrees with the public convention on these coordinates.
Agreement of programs does not settle the normative choice. Lean proves store/report equality on
specified graph domains and locates the changed auxiliary occurrence when final reports differ.
[Coordinate witness and trace](validation/ring-chronology/OriginMetricSpiro.lean) ·
[Alternative raw evaluator](TetraStereo/Engine/RingOriginMetricReport.lean) ·
[Disagreement theorem](TetraStereo/Engine/RingOriginCausal.lean)

An auxiliary mismatch need not change a final descriptor. The VS084 fixture, using published
one-based atom numbers, finds R versus S on path 4–5–6–7–1–2–3 in batch 4 for root 4,
while that root keeps S/R. Its strict constitutional order fixes the root independently of
auxiliary stores; root 1 has store agreement. The fixture records the computation, and a separate
Lean theorem proves immunity of strict constitutional tetrahedral roots. The remaining challenge
is determining which disagreements propagate at roots whose constitution ties.
[VS084 replay](validation/ring-chronology/OriginTwinVS084.lean) ·
[Strict-root theorem](TetraStereo/Engine/RingOriginTwinStore.lean)

The accumulated-reference regenerated, grouped, public hydrogen-consensus and pinned Centres
procedures remain distinct. Internal source exactness does not establish full CIP correctness.
Independent justification of internal-edge priorities, rule applicability, centre coverage,
reference lifetime, promotion decisions and external source approval remains open.
See [ring status](RING_STATUS.md) and the [API guide](docs/ring-evaluator.md).

## The proved connection

```mermaid
flowchart TB
    M["Certified molecule<br/>Graph, configuration and geometry"]
    E["Ordered evaluator"]
    J["Rule and orientation judgments"]
    O["Agreement on the final report<br/>Assigned descriptor or justified refusal"]
    M --> E
    M --> J
    E -. "Generated auxiliary descriptors" .-> J
    E --> O
    J --> O
```

**Proved:** this final-report connection on the explicitly restricted acyclic physical domain
below, with no molecule-size bound. **Still open:** agreement with the full independent `CIPSpec`
across the intended domain, including general rings with interdependent centres. The dotted arrow
shows why a final-report theorem using the evaluator's own intermediate labels is not yet that
full fixed-point theorem.

## What is proved

[`DeclarativeCIP`](TetraStereo/OneCenter/DeclarativeCIP.lean) supplies a relational framework,
parameterized by rule and orientation judgments. The acyclic final-report theorem instantiates it with
[`multiReferenceProblem`](TetraStereo/OneCenter/DeclarativeCIPMultiReferenceProblem.lean) and
[`geometricOrientation`](TetraStereo/OneCenter/LocalizedActualOrderedRootDeclarativeDescriptor.lean).
Its `CIPSpec` expresses simultaneous consistency of the descriptor map with the specification.
Each result below holds under its linked domain definition.

Here, *acyclic* means without rings, *root* is the centre currently being evaluated,
*auxiliary descriptors* are intermediate labels used during recursive comparisons, and
*refusal* means returning no descriptor.

### Whole-molecule final report

At every detected centre, the ordered evaluator's optional outcome equals the specified outcome.
It refuses exactly when nothing is licensed, without assuming evaluator success.
See [`final_outcome_iff`](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeCorrectness.lean).

**Scope:** any finite size in the [acyclic physical domain](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeDomain.lean):
single bonds, constant charge, no double-bond records; calibrated rigid or terminal-twin non-root
centres; properly distinguishable root branches and corresponding root geometry.

This result uses the evaluator's own intermediate descriptors; it does not yet establish the full
independent `CIPSpec` connection.

### Eight-rule root connection

The ordered comparison returns `gt`/`lt` exactly for declarative strict priority in the corresponding
direction, and `eq` exactly when all eight ordinary rules tie. Multiple equally nearest reference
centres are supported. See the [comparison theorems](TetraStereo/OneCenter/LocalizedActualOrderedRootEightRuleConnection.lean).

**Scope:** the same acyclic physical domain. Rules 3 and 4c add no decision after earlier rules
tie on this domain; general Rule 6 correctness is not established.

### Multi-reference fixture

<p align="center">
  <a href="TetraStereo/OneCenter/LocalizedTwoReferenceFixtureRootLetter.lean">
    <img src="assets/two-reference-fixture.svg" width="580" alt="Schematic of the 33-atom fixture's root: chlorine has priority 1, nitrogen arm 3 has priority 2, its mirror-related nitrogen arm 18 has priority 3, and hydrogen has priority 4. The proved root descriptor is lowercase r.">
  </a>
</p>

The ordered evaluator's root descriptor is pseudoasymmetric `r`. Two mirror-image nitrogen arms
tie on every rule before Rule 5, which separates them. See
[`root_letter`](TetraStereo/OneCenter/LocalizedTwoReferenceFixtureRootLetter.lean).

*Schematic of the root, with atom numbers from the Lean fixture. The two nitrogen arms are
mirror-related; Rule 5 puts arm 3 before arm 18. The complete 33-atom input and geometry are in
the linked source.*

**Scope:** one [33-atom molecule](TetraStereo/OneCenter/LocalizedTwoReferencePseudoasymmetryFixture.lean)
that exercises the general machinery.

### Cyclic root keys

At the rule-major evaluator's final root, a prior tie holds exactly for physically enantiomorphic
ligand pairs. See [`priorTie_iff_enantiomorphic`](TetraStereo/OneCenter/LocalizedCyclicRootPhysicalCorrectness.lean).

**Scope:** [rings allowed](TetraStereo/OneCenter/LocalizedCyclicRootPhysicalSetup.lean), with single
bonds, constant charge, calibrated rigid or terminal-twin non-root centres, properly distinguishable
root branches and corresponding root geometry.

The whole-molecule result consults the evaluator's own auxiliary descriptors and does not
establish `CIPSpec` at every auxiliary occurrence. These results do not establish assignment
correctness for general rings or for every evaluator path in the library.
[`assert_kernel_only`](TetraStereo/KernelOnly.lean) guards the whole-molecule, fixture and cyclic
endpoints and the lemmas behind the eight-rule connection. It admits only Lean's three standard
axioms, and it rejects `sorry` and native-evaluation trust. Whether the specification is faithful
to chemistry is a separate scientific question, and we want experts to press on it.

## The proof frontier

The regenerated exact-source interface joins letters, casing and refusals for its named
procedure. The public hydrogen-consensus report has a separate recursive source characterization
and presentation theorems. The earlier hydrogen and phosphorus failure cases are repaired;
the rerooted Rule 1b witness exposes a remaining normative choice with observable final effects.
Internal source derivations retain their local definitions and do not establish independent
chemical fidelity. See [RING_STATUS.md](RING_STATUS.md) and the [API guide](docs/ring-evaluator.md).

The domain hypotheses, including single bonds and constant formal charge, also need separate
extensions toward the intended molecular domain. The earlier acyclic results and fixture above
remain useful scoped results; they do not by themselves establish the full independent `CIPSpec`.

## Collaborate

Start with one claim, one hypothesis or one molecule. Contributions can review a rule
interpretation, simplify a proof, supply a counterexample, or take ownership of a larger argument.

- **Lean and formal-methods researchers:** independent recursive comparison coverage,
  nested-reference fidelity, the full specification join, and simplifying existing proofs.
- **Stereochemists:** whether the concrete rule judgments capture the sequence rules, counterexamples
  (rings, pseudoasymmetry, multiple references), and the intended molecular domain.

You do not need to read Lean proofs to review the chemistry. Start with the prose documentation
of the [concrete rule judgments](TetraStereo/OneCenter/DeclarativeCIPMultiReferenceProblem.lean)
and [geometric orientation](TetraStereo/OneCenter/LocalizedActualOrderedRootDeclarativeDescriptor.lean);
`DeclarativeCIP` describes their framework. Domain fields list the physical hypotheses, and the
fixture is written out atom by atom.

To begin, open a *Proof or specification* issue that names the declaration and the claim boundary
you propose. For chemistry, open a *Chemistry result disagreement* issue with the molecule and your
sequence-rule reasoning. If you have not run the evaluator, enter “not run; proposed counterexample”
in the result field. Counterexamples are useful without a repair. See
[CONTRIBUTING.md](CONTRIBUTING.md).

## Concept map

| Concept | Declaration | Source |
| --- | --- | --- |
| Rule slots and precedence, including proposed Rule 6 promotion | `SequenceRule` | [DeclarativeCIP](TetraStereo/OneCenter/DeclarativeCIP.lean) |
| Concrete ordinary-rule judgments for the scoped bridge | `multiReferenceProblem` | [MultiReferenceProblem](TetraStereo/OneCenter/DeclarativeCIPMultiReferenceProblem.lean) |
| Descriptor from ranked ligand coordinates | `geometricOrientation` | [Geometric orientation](TetraStereo/OneCenter/LocalizedActualOrderedRootDeclarativeDescriptor.lean) |
| Framework priority; tie across all rule slots | `Problem.Higher`, `Problem.Tied` | [DeclarativeCIP](TetraStereo/OneCenter/DeclarativeCIP.lean) |
| Consistent descriptors for a whole molecule | `CIPSpec` | [DeclarativeCIP](TetraStereo/OneCenter/DeclarativeCIP.lean) |
| Final descriptor at a centre, or refusal | `FinalTetrahedralOutcome` | [FinalTetrahedralOutcome](TetraStereo/OneCenter/DeclarativeCIPFinalTetrahedralOutcome.lean) |
| Mirror transport with no proper transport between branches | `Enantiomorphic` | [BranchSymmetry](TetraStereo/OneCenter/RootedTetrahedralBranchSymmetry.lean) |
| Acyclic and cyclic physical domains | `OrderedTreePhysicalDomain`, `CyclicRootPhysicalDomain` | [acyclic](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeDomain.lean), [cyclic](TetraStereo/OneCenter/LocalizedCyclicRootPhysicalSetup.lean) |

## Ring configurations and descriptor recovery

How much geometry can you recover from a list of stereochemical descriptors? In one five-membered ring, changing three other local hands makes a single fixed carbon read R, S, r, s, or unassigned. The public examples include a forward calculation and an inverse calculation that counts the configurations compatible with an observation. [Five outcomes at one carbon](docs/papers/five-descriptors-at-one-ring-carbon.md) · [Recovering configurations](docs/papers/ring-configuration-recovery.md)

Other studies examine how a nested ligand comparison can change an alkene assignment, how to distinguish mirror configurations of a seven-site cage under straight-bond motion, and how two distinct glycan structures can share a computed systematic name. [Branched ligand priorities](docs/papers/fork-class-priority.md) · [Seven-site cage](docs/papers/strict-seven-site-cage.md) · [Glycan structures and names](docs/papers/glycan-name-collisions/README.md)

For each end of a ring alkene, the endpoint reader can encode a strict atomic-number comparison in an acyclic molecule with one tetrahedral centre. In a census of 226 isotope-labelled hydrocarbon skeletons, this gave a deciding sphere and senior carrier for 332 of 452 ends. In the other 120, the unlabelled carriers could exchange and direct isotope substitution distinguished them. The table records which test decided each end. [Endpoint readings](docs/papers/data/alkene-endpoint-comparisons/tree.tsv) · [Reader](tools/alkene_rule1a_reporter.py) · [Molecular replay](validation/ring-chronology/check_alkene_tree_reporters.py) · [Lean proof of the direct isotope bound](TetraStereo/Combinatorics/AlkeneIsotopeCover.lean)

## Working with the source

Sources live in [OneCenter](TetraStereo/OneCenter) (models, algorithms, proofs),
[Engine](TetraStereo/Engine), [Certificate](TetraStereo/Certificate),
[Examples](TetraStereo/Examples) and [UniversalProof](TetraStereo/UniversalProof). The
[module inventory](source-modules.json) records 4,876 maintained Lean modules, or 4,877 source
files with the umbrella. A module count is
not a theorem count, and the words "complete" or
"universal" in a name do not override the hypotheses of its declarations.

The toolchain is Lean 4.28.0 with Mathlib v4.28.0. The safe first step is a static check that
needs only Python 3.11+ and Git and does not run Lean:

```sh
python3 -B tools/check_source_tree.py
```

Build selected modules under an enforced memory limit. GitHub runs static source checks.
The December 3 check selected the public API and the all-order cumulene descriptor proof,
using the existing development cache and a 6 GiB process-tree limit with swap disabled.
The validation driver checks the physical donor frames, their parities and the resulting
public descriptors. Later focused checkpoints cover the December 3–4 additions using predecessor caches.
This update checks the exported sources and links without rebuilding. A clean build of the full
distribution remains unverified.
[Build instructions](BUILDING.md) · [Verification record](RING_STATUS.md#verification-boundary)

## Citation and license

Directed by M. Reale, Ph.D. Development and algorithm design are AI-assisted. Cite the exact
commit you used ([CITATION.cff](CITATION.cff)). Licensed under [Apache 2.0](LICENSE).
