# Evaluating tetrahedral rings

The existing grouped API freezes completed auxiliaries during each promotion trial and uses
parent-by-parent Rule 4b traversal. Its rebuilt zero-mass counterpart has an equality theorem
for the complete recursive state and report. A reachable cross-parent witness now shows that
this grouped traversal differs from full-path whole-sphere ordering.
[Counterexample](../validation/ring-chronology/Rule4bCrossParent.lean)

The public `Engine.ringMolecularReportFromRaw?` now uses
[`RingHydrogenReport.fromRaw?`](../TetraStereo/Engine/RingHydrogenReport.lean). It completes
ordinary hydrogens, supplies selected pyramidal frames and requires agreement of the whole
requested report over every admitted orientation of unplaced P–H bonds. Each reading has its
own recursive molecular source derivation, including deeper auxiliary assignments. Request
order, repeats and completed refusals are preserved. The domain theorem explicitly requires
placement admission and agreement; it is not an unconditional success theorem.
[Source equivalence](../TetraStereo/Engine/RingHydrogenReport.lean) ·
[Domain characterization](../TetraStereo/Engine/RingHydrogenReportDomain.lean)

The full-path source theorem and the newer population/inventory connections characterize their
named local priorities and publication rules. The earlier hydrogen/phosphorus failure controls
are repaired. Independent chemical fidelity remains open, including the Rule 1b distance choice
at rerooted auxiliaries described below.

The accumulated-reference regenerated profile and pinned Centres 1.0 adapter remain separately
named procedures. Agreement with any one procedure does not establish agreement with another.

## Constitutional and coupled-oxime readers

These opt-in readers have separate domains from `ringMolecularReportFromRaw?`.

| Task | Public name or module entry point |
| --- | --- |
| Rank written ligands through isotope priority on perfectly matched mancude components | `ringMancudeConstitutionalRank?` |
| Read an external C=C using independent endpoint roots | `ringMancudeConstitutionalAlkene?` |
| Read a neutral tetrahedral carbon with four strictly constitutionally ranked ligands | `ringMancudeConstitutionalTetrahedral?` |
| Read the recognized cyclic oxime's coupled descriptors | `ringCyclicOximeReport?` |
| Compare constitutional outcomes across shared mixed policies | `RingMixedPolicyReport` |

The mancude aliases are defined in
[`RingMancudeConstitution`](../TetraStereo/Engine/RingMancudeConstitution.lean).
Its intake requires explicit atoms and hydrogens and a perfect matching on each detected
conjugated ring component. It removes internal π orders and installs terminal copies using
feasible-partner atomic-number means and attachment distances. Rule 2 reads real-atom isotope
masses. A constitutional tie does not supply later stereochemical priority. Lean proves that
admitted matching changes preserving incident double-bond counts leave every observation on
the prepared graph unchanged. This uses the 2018 attachment-distance proposal; independent
chemical approval remains separate.

The [nonmancude valence theorem](../TetraStereo/Engine/RingAlkeneValencePolicy.lean) proves
full recursive key independence from modeled mixed real/duplicate precedence on its own intake,
with a fixed outward digraph and metric. It does not make independent-root and entered-root
readings coincide. For other retained trees,
[exact search](../TetraStereo/Engine/RingMixedPolicyReport.lean) uses one policy throughout all
sorts and comparisons. [Transitive extension](../TetraStereo/Engine/RingTransitivePolicy.lean)
further filters the outcomes by whether a global transitive policy realizes the transcript.
Search cost can grow exponentially with the distinct mixed questions encountered.

The [cyclic oxime reader](../TetraStereo/Engine/RingCyclicOxime.lean) computes local auxiliary
orders and checks their agreement under two target π-copy treatments. Its profile and parity
proofs retain explicit hypotheses; it is not a general imine or arbitrary-coordinate success
claim. See the [current scope and verification boundary](../RING_STATUS.md).

## Occurrence-relative alkene and core-copy readers

The new `Engine.ringAlkeneAuxiliaryBond?` ranks alkene ends through occurrence-relative
Rule 3, including reciprocal dependencies between remote double bonds. The separate
`ringAlkeneStereoFromRaw?` also uses supported tetrahedral donors to return E/Z or
seqCis/seqTrans. These extend the opt-in alkene routes; they do not replace the single-bond
hydrogen-consensus report. Molecular proofs cover the written cyclobutane diene, a bridged diene
and a fused triene. The target-bond noninterference theorem allows every change to that bond's
own auxiliary observations without changing its end priorities.
[Evaluator and theorems](../TetraStereo/Engine/RingAlkeneAuxiliary.lean) ·
[Molecular laws](../validation/ring-chronology/AlkeneAuxiliary.lean)

Cumulene APIs now distinguish a chosen descriptor from copy-policy consensus. The project's
conditional reader counts each direct terminal C=C once and retains ordinary interior duplicates.
`ringCumuleneInteriorConsensus?` varies only interior choices; the stricter
`ringCumuleneInvariantDescriptor?` varies terminal choices too. A new localized-carbenium triene
separates these conventions: retained interior copies give E where single interior edges give Z
on its cyclic ethyl control. Centres and Jmol disagree on these saved structures. The kernel
checks the relevant molecular comparisons; agreement with either implementation is not source approval.
[Core-copy policies](../TetraStereo/Engine/RingCoreCopies.lean) ·
[Discriminating molecular controls](../validation/ring-chronology/CumuleneInterior.lean) ·
[Source interpretation and replay limits](../validation/ring-chronology/random-rings/alkene-auxiliaries/README.md)

Import `TetraStereo.Engine.PublicAPI` for the aliases. The alkene calls take a raw molecule,
coordinates and zero-based endpoint IDs. The Rule 3 route requires valence-complete neutral C/H
input with supported isolated double bonds and can handle multiply bridged endocyclic graphs.
Missing references, active dependencies or unusable geometry can leave it undetermined.
The donor-aware and cumulene routes have their own structural checks; use each declaration's
domain rather than transferring admission from another endpoint.

| Task | Public name |
| --- | --- |
| Return ranked alkene ends and Rule 3 deciding spheres | `ringAlkeneAuxiliaryBond?` |
| Return E/Z or seqCis/seqTrans with supported tetrahedral donors | `ringAlkeneStereoFromRaw?` |
| Apply the terminal-once/interior-expanded cumulene convention | `ringCumuleneDescriptorFromRaw?` |
| Locate one interior bond that changes an assigned descriptor | `ringCumuleneInteriorAudit?` |
| Replay a supplied interior selection | `ringCumuleneInteriorChoice?` |
| Measure the interaction for a specified descriptor or refusal | `ringCumuleneInteriorInteraction?` |
| Audit all interior choices with terminals fixed | `ringCumuleneInteriorConsensus?` |
| Require agreement across terminal and interior choices | `ringCumuleneInvariantDescriptor?` |
| Check a supplied planar stereogenic unit | `ringPlanarStereoInvariant?` |
| Rank trigonal faces in a common molecular view | `ringAlkeneFaces?` |

For an audit, supply the same raw molecule, coordinates and terminal atom IDs as for
`ringCumuleneDescriptorFromRaw?`. A result of `some (.invariant d)` certifies agreement over
all interior choices with the terminals counted once. A result of `some (.sensitive d c)`
gives two choices to pass to `ringCumuleneInteriorChoice?`. The first, `c.background`,
returns `some d`. The second, `c.background ++ [c.bond]`, returns `c.afterReading`, which
may be a different descriptor or `none`. An outer `none` from the audit means the baseline
did not assign a descriptor. Bond pairs use zero-based atom IDs oriented along the perceived axis, from the
lower-numbered terminal to the higher-numbered terminal, in traversal order. Swapping the
terminal arguments leaves that order unchanged.

Pass a raw molecule, coordinates, terminal IDs, an ordered selection of interior bonds and
a target reading to `ringCumuleneInteriorInteraction?`. Use `some d` for a particular
descriptor and `none` for an undetermined reading. On a valid selection, `some true` means
an odd number of its subchoices produced the target and `some false` means an even number.
An outer `none` rejects the request. Combining these coefficients by exclusive-or across
all subchoices reconstructs whether the public reading equals the target. The general
calculation considers up to `2^k` subchoices for `k` selected bonds.
[Soundness and reconstruction](../TetraStereo/Engine/RingAlkeneAuxiliary.lean) ·
[Molecular interaction controls](../validation/ring-chronology/CumuleneInteriorInteractions.lean)

For the generated shared-donor ring family, import
`TetraStereo.Examples.CumuleneRingEndTheorem` to use `public_ring_descriptor`.
Given the family order and an ordered sublist of its physical interior bonds, the theorem
computes the result of `ringCumuleneInteriorChoice?` on the supplied coordinates. At
positive odd orders full suppression changes seqTrans to seqCis. At positive even orders
it changes m to p. The order-zero case returns p for its only valid selection.
[Descriptor theorem](../TetraStereo/Examples/CumuleneRingEndTheorem.lean) ·
[Public replay](../validation/ring-chronology/CumuleneRingEndRank.lean)

The initial subset search can take exponentially many readings. Once it finds a differing
subset, it bisects prefix lengths to locate one decisive addition, even when intermediate
readings change more than once. The witness need not be unique. On the cyclic ethyl fixture
at seed 41984, the two choices are `[]` and `[(2,3)]`, which give E and Z on both geometries.
[Public equivalence](../TetraStereo/Engine/RingAlkeneAuxiliary.lean) ·
[Executable control](../validation/ring-chronology/CumuleneInterior.lean)

A consensus endpoint returning outer `none` must not be read as agreement or as a completed
chemical refusal. The chosen-policy descriptor and the consensus audits answer separate questions.
The planar call requires a witnessed plane and physical reference data; it does not discover
arbitrary planar stereogenic units.

The [auxiliary/core replay guide](../validation/ring-chronology/random-rings/alkene-auxiliaries/README.md)
links the exact fixtures, source passages and commands. It separates kernel molecular proofs,
finite conformer panels and implementation comparisons. Prepare only the selected Lean dependencies
with the bounded helper and run each driver in the enforced aggregate-memory scope. The
interior-copy Python replay additionally needs RDKit 2025.09.6, digest-matching Jmol jars and the
pinned Centres 1.0 jar, plus Java source-file launching with sibling sources.

## Cyclic-alkene geometry and priority conventions

The opt-in `Engine.ringAlkeneEndpointRootedBond?` now ranks each exterior ligand pair from
its own physical alkene endpoint, retaining ordinary multiple-bond expansion. It requires strict
Rule 1a ranks at both ends and returns geometric E/Z independently of preferred-name omission.
It gives Z on the saved cis geometries of both 1-octylcyclooctene and 1-decylcyclodecene. The
conservative endocyclic endpoint, diagnostic alternatives and five-reading naming projection
retain their separate behavior.
[Endpoint evaluator](../TetraStereo/Engine/RingAlkeneConfiguration.lean) ·
[Source interpretation and molecular evidence](../validation/ring-chronology/random-rings/cyclic-alkene-configuration/source-adjudication.md)

Custer's designated-endpoint construction supports this reading, but applying it independently to
both ends remains an explicit interpretation. The Blue Book alkene drawing and the 16 labelled
endocyclic bonds in the pinned reference suite do not settle the disputed exterior return.
Lean proves that a real return to the opposite carbon supplies distinct terminal ring-closure
and multiple-bond copies of the starting atom. For the straight-chain profiles, the ring wins at sphere `min(r, L + 1)`, where `r`
is the ring size and `L` is the number of carbons in the alkyl chain. This formula holds for
arbitrary profile lengths. Its molecular replay covers 252 fully hydrogenated graphs.
[Return theorem](../TetraStereo/Engine/RingEndocyclicCoreCut.lean) ·
[Profiles and endpoint](../TetraStereo/Engine/RingAlkeneConfiguration.lean)

For a supported endocyclic monoalkene, `Engine.ringEndocyclicBondFromRaw?` returns E/Z
when both ligand orders resolve before the comparison reaches ring closure and geometry decides.
If an order remains unresolved, the evaluator checks four ways to start the two ligand comparisons
and returns E/Z only when they agree. Small rings can give a preferred-name omission.
`ringEndocyclicAnalysisFromRaw?` exposes the four readings and any conditional graph-exchange prediction.
[Endocyclic analysis and certificates](../TetraStereo/Engine/RingEndocyclicClosure.lean)

For a selected C=C, `Engine.ringAlkeneConfigurationFromRaw?` reports ring-relative cis/trans,
four root-history readings, a root multiple-bond-copy control and the naming policy. Its preferred
E/Z projection requires all five priority readings to agree when E/Z is required.
`ringAlkeneDetachedBondFromRaw?` separately returns conditional E/Z under whole-bond detachment.
The general remote-stability theorem derives unchanged detached ligand tables from unchanged
exterior graph components. Selecting that convention on this basis still assumes remote stability
is the appropriate chemical requirement; normative source interpretation remains open.
[Configuration report](../TetraStereo/Engine/RingAlkeneConfiguration.lean) ·
[Detachment and locality](../TetraStereo/Engine/RingAlkeneLocality.lean)

The difference is observable: the saved cis 1-decylcyclodec-1-ene gives E with the whole C=C as
core and Z with independent starts. The occurrence-tree theorem identifies exactly when a
nonterminal return to the other alkene carbon separates entered and fresh exploration. Published
geometries, controlled remote substitutions and finite software comparisons test these definitions;
they do not establish universal chemical correctness or make the alternatives interchangeable.
[Core-cut theorem](../TetraStereo/Engine/RingEndocyclicCoreCut.lean) ·
[Cyclic-alkene evidence and source adjudication](../validation/ring-chronology/random-rings/cyclic-alkene-configuration/README.md)

The ordinary endocyclic call takes a fully written neutral monocyclic C/H monoalkene and its
coordinates. Outer `none` means undetermined. A successful call returns either a naming-policy omission
(`some .omitted`) or an E/Z assignment (`some (.assigned d)`). The diagnostic call retains disagreements and
conditional exchange predictions without promoting them to ordinary E/Z.

The selected-bond call has the form
`Engine.ringAlkeneConfigurationFromRaw? molecule coordinates i j`, using zero-based atom IDs.
It admits its broader monocyclic noncumulated domain with supported exterior O/halogen atoms.
The report's `ringGeometry?` and `preferred?` answer different questions. A preferred-name omission
can coexist with measured geometry; disagreement among conventions can leave `preferred?` empty.
The detached bond call also takes `i j` and computes one explicitly named priority convention.

The endpoint-rooted call takes `molecule coordinates i j`, with zero-based selected-bond IDs.
It shares the selected-bond structural domain, requires complete coordinates and strict Rule 1a
orders, and returns outer `none` when the calculation is unresolved. It can return E/Z where
`preferred?` omits the descriptor or rejects disagreement among the five conventions. Its endpoint
swap law is proved; this does not assert that all alternative policies agree.
The [generated series](../validation/ring-chronology/EndpointRootedAlkylSeries.lean) checks 252
written molecular comparisons. Run it only after focused dependency preparation and inside the
required aggregate-memory scope. The [source guide](../validation/ring-chronology/random-rings/cyclic-alkene-configuration/source-adjudication.md)
records successful finite replays and the kernel reduction that exceeded its 8 GiB scope.

Replay instructions, exact fixtures and source limits are in the
[cyclic configuration guide](../validation/ring-chronology/random-rings/cyclic-alkene-configuration/README.md)
and [closure-history guide](../validation/ring-chronology/random-rings/endocyclic-closure/README.md).
Their Lean drivers require selected dependencies prepared with the bounded build helper and
execution under the enforced aggregate-memory scope. Python fixture checks and finite external
program comparisons remain separate evidence from the kernel theorems.

## Selected monoalkenes and exocyclic bonds

A separate live endpoint now extends selected tetrahedral requests to fully written neutral
C/H monoalkenes: `Engine.ringMolecularReportWithMonoalkenesFromRaw?`. The existing
`ringMolecularReportFromRaw?` retains its single-bond hydrogen-consensus route. The extended
endpoint uses that same route on all-single-bond inputs; a written double bond selects its
restricted monoalkene calculation. `Engine.ringExocyclicBondFromRaw?` separately reads the
supported exocyclic bond itself, including E/Z or seqCis/seqTrans outcomes and witnessed refusals.
[Live APIs and scope](../TetraStereo/Engine/PublicAPI.lean) ·
[Evaluator and route theorem](../TetraStereo/Engine/RingMonoalkeneReport.lean)

On the specified bicyclo[3.1.0]hex-2-ene graph, Lean proves the atom report for every coordinate
table and request list. The drawing gives the Blue Book’s 1S,5R and its reflection gives 1R,5S.
For every coordinate table, separate theorems cover the exocyclic bond on VS214 and VS246
and the requested atoms on each graph (zero-based IDs 5 and 11 on VS214, and 5 on VS246).
For a recognized two-ring family, bond and atom readings share configuration: Z,r,r or E,s,s.
A single ring end instead gives seqCis,R or seqTrans,S, exchanged by reflection.
[Molecular Rule 1b example](../TetraStereo/Examples/BlueBookBicyclohexene.lean) ·
[Exocyclic molecular reports](../TetraStereo/Examples/ExocyclicRingReports.lean)

The new axis-cut theorem proves locality of exterior ligands at a checked separating bond,
including ring duplicates at arbitrary depth. Recognized paired attachments have their own
occurrence-specific Rule 4b/5 certificates. These results do not cover all stereochemical ties,
general endocyclic stereochemical ties or general multiple-bond chemistry. The cyclic interfaces above have separate scopes. Finite differential replays and
constitutional sweeps are separate evidence from these kernel theorems.
[Axis locality](../TetraStereo/Engine/RingAxisCut.lean) ·
[Paired auxiliary readings](../TetraStereo/Engine/RingPairedAxis.lean) ·
[Replay cases and limits](../validation/ring-chronology/random-rings/README.md)

The monoalkene branch requires exactly one C=C and otherwise single bonds, complete written
hydrogens, neutral nonaromatic valence-satisfied C/H atoms, no isotope masses and a full coordinate
table. Constitutional atom assignments need four strictly ordered complete keys and nonzero
volume. Recognized stereochemical ring ties have separate handling; other unresolved atom requests
fail as a whole. A successful atom row with no label is a completed refusal.

For the constitutional bond route, the C=C must separate its ends and at least one end must be
cyclic. Four exact side products perpendicular to the axis must consistently support the geometry.
A bond call returns `some (.refused .notStereogenic)` for a witnessed ligand interchange; unsupported input or
unresolved priorities/geometry give outer `none`. The public reflection law includes failures,
fixes E/Z, and exchanges seqCis/seqTrans.

After bounded preparation of the selected dependencies, the pinned source control is:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  lake env lean --run validation/ring-chronology/VS242PublicReport.lean \
    --monoalkenes .cache/compounds_3d.sdf
```

This checks VS069/172/174 constitutional atom assignments and VS214/246 stereo controls, with
reflections and the documented numbering/geometry variations. It is a finite replay. The
[axis replay guide](../validation/ring-chronology/random-rings/README.md) documents
the separate 105-case spatial replay and 3,372-attachment constitutional sweep, dependencies,
commands and remaining limits. Use the same bounded Lean policy for those drivers.

## Lean entry points

Import the selected module rather than building the whole library.

| Task | Entry point | Source |
| --- | --- | --- |
| Rank each cyclic alkene end from its own root | `Engine.ringAlkeneEndpointRootedBond?` | [Endpoint-rooted geometric E/Z](../TetraStereo/Engine/RingAlkeneConfiguration.lean) |
| Read an endocyclic bond or inspect the four priority readings | `Engine.ringEndocyclicBondFromRaw?`, `ringEndocyclicAnalysisFromRaw?` | [Closure report](../TetraStereo/Engine/RingEndocyclicClosure.lean) |
| Inspect selected cyclic C=C geometry and naming | `Engine.ringAlkeneConfigurationFromRaw?` | [Configuration report](../TetraStereo/Engine/RingAlkeneConfiguration.lean) |
| Read conditional whole-bond detached E/Z | `Engine.ringAlkeneDetachedBondFromRaw?` | [Detachment](../TetraStereo/Engine/RingAlkeneLocality.lean) |
| Extend atom requests to supported monoalkenes | `Engine.ringMolecularReportWithMonoalkenesFromRaw?` | [Monoalkene route](../TetraStereo/Engine/RingMonoalkeneReport.lean) |
| Read a supported exocyclic bond | `Engine.ringExocyclicBondFromRaw?` | [Bond route](../TetraStereo/Engine/RingMonoalkeneReport.lean) |
| Admit and evaluate requested zero-based raw atom IDs | `Engine.ringMolecularReportFromRaw?` | [Hydrogen-consensus raw API](../TetraStereo/Engine/RingHydrogenReport.lean) |
| Evaluate requested typed atoms | `Engine.ringMolecularReportForAtoms?` | [Public API](../TetraStereo/Engine/PublicAPI.lean) |
| Evaluate every detected centre / every carbon | `Engine.ringMolecularReport?`, `ringMolecularCarbonReport?` | [Hydrogen-consensus report](../TetraStereo/Engine/RingHydrogenReport.lean) |
| Obtain raw graph / admitted report equivalence | `Engine.ringMolecularReportFromRawExact`, `ringMolecularReportExact` | [Public theorem aliases](../TetraStereo/Engine/PublicAPI.lean) |
| Evaluate the underlying full-path report | `RingFullPathReport.forAtoms?` | [Full-path report](../TetraStereo/Engine/RingFullPathReport.lean) |
| Evaluate the compatible grouped procedure | `Engine.ringGroupedMolecularReport?` | [Public API](../TetraStereo/Engine/PublicAPI.lean) |
| Evaluate the rebuilt zero-duplicate-mass report | `RingRebuiltStereo.report?` | [Rebuilt report](../TetraStereo/Engine/RingRebuiltStereo.lean) |
| Select highest-ranked Rule 4b occurrence references | `RingReferenceVotes.molecular?` | [Reference selector](../TetraStereo/Engine/RingReferenceVotes.lean) |
| Check a sufficient Rule 6 refusal cut | `RingPromotionCut.refusal?` | [Cut certificate](../TetraStereo/Engine/RingPromotionCut.lean) |
| Admit raw or SMILES input and coordinates | `LocalizedChemicalRing.admitRawSpatial?`, `admitSmilesSpatial?` | [Public ring API](../TetraStereo/Engine/LocalizedChemicalRingPublic.lean) |
| Evaluate the regenerated profile | `LocalizedChemicalRing.analyze .accumulatedReferencesRegenerated` | [Public ring API](../TetraStereo/Engine/LocalizedChemicalRingPublic.lean) |
| Evaluate one detected centre | `LocalizedChemicalRing.centerOutcome` | [Centre projection](../TetraStereo/Engine/LocalizedChemicalRingCenterProjection.lean) |
| Obtain unique exact source meaning from admitted coordinates | `existsUnique_exactSourceMeaning_of_coordinates` | [Exact certificate](../TetraStereo/Engine/LocalizedChemicalRingExactCertificate.lean) |
| Evaluate a matched frozen-auxiliary control | `LocalizedChemicalRing.frozenCenterOutcome` | [Frozen execution](../TetraStereo/Engine/LocalizedChemicalRingFrozenExecution.lean) |
| Run or replay pinned Centres | `CentresRing.analyze`, `CentresRing.checkReceipt` | [Centres API](../TetraStereo/Engine/CentresRing.lean) |
| Check recursive molecular comparisons and publications | `CentresRing.Molecular.checkSourceReceipt` | [Molecular derivation](../TetraStereo/Engine/CentresRingDerived.lean) |
| Derive casing from original and reflected priority readings | `CentresRing.MirrorCasing.analyze`, `check` | [Mirror API](../TetraStereo/Engine/CentresRingMirror.lean) |

Import `TetraStereo.Engine.PublicAPI` for the `Engine` aliases. The raw call has the form
`Engine.ringMolecularReportFromRaw? molecule coordinates [0, 2, 0]`. IDs are zero-based;
request order and repeats are preserved. Outer `none` includes structural or coordinate failure,
out-of-range IDs, failed admission of a placement and disagreement between placement reports.
A successful row `(id, none)` records an agreed completed refusal. Agreement is checked over the
whole request, so changing the requested inventory can change whether a request is decided.

The public API materializes ordinary H atoms and explores unplaced P–H orientations. The written
placement and signature theorems relate these readings to finite representatives of the admitted
geometries. Making a uniquely fixed completion explicit preserves the requested result under
the materialization theorem's hypotheses. On hydrogen-complete admitted input, valid IDs and the
stated full/nondegenerate coordinate hypotheses yield a unique report.
[Materialization and totality](../TetraStereo/Engine/RingHydrogenReport.lean) ·
[Written readings](../TetraStereo/Engine/RingWrittenHydrogenReadings.lean) ·
[Placement signatures](../TetraStereo/Engine/RingPlacementSignatures.lean)

Bond-list permutation preserves the literal raw response through this pipeline, including failure
and invalid IDs. The presentation theorem additionally permits stored neighbor order to change
between independently admitted inputs satisfying its graph/coordinate conditions. Import
`PublicAPI` for `ringMolecularReportRawBondOrder`, `ringMolecularReportBondOrder` and
`ringMolecularReportPresentation`. [Presentation proof](../TetraStereo/Engine/RingBondRecordOrder.lean)

The older `Engine.ringGroupedMolecularReport?`, `ringGroupedCarbonReport?`, and their correctness
aliases retain their earlier grouped behavior. They are compatibility entry points, not aliases
for the new full-path molecular report.

These inputs are finite, single-bond, constant-charge molecules with explicit structural
admission. The physical theorems require calibrated nondegenerate coordinates at detected
centres. `coordinatesAdmitted` supplies a separate gate; structural admission alone is insufficient.
Supply coordinates in the raw input's atom order; the public hydrogen pipeline constructs its completed readings. The separately named SMILES/parser interfaces have their own expanded atom order. Refusal is a report entry with
no descriptor; admission, execution or transcript failures are errors.

The exact certificate covers source-priority letters, casing and refusal at every detected root,
under its hypotheses. The [chronology theorem](../TetraStereo/Engine/LocalizedChemicalRingChronologyCertificate.lean)
requires a changed downstream auxiliary reading when frozen and regenerated outcomes differ.
The frozen control freezes auxiliary observations while retaining the underlying comparator,
root discovery, geometry and readback. It is a diagnostic control, not a substitute for Centres.

## Replaying frozen-auxiliary controls

Prepare only the selected fixture's dependencies using [BUILDING.md](../BUILDING.md), inspecting
the bounded helper's `--check` plan first. Run the fixture under an enforced aggregate memory
scope as well. For example, after those dependencies are prepared:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  lake env lean --run validation/ring-chronology/ReferenceVoteRing.lean
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  lake env lean --run validation/ring-chronology/ReferenceVoteRing.lean --grouped
```

The [48-atom fixture](../validation/ring-chronology/ReferenceVoteRing.lean) defaults to rebuilt
evaluation. It checks that nine geometric reference occurrences select S by five to four,
and R on reflection. The `--grouped` replay checks the same references with grouped publication.
The [unequal-rank control](../validation/ring-chronology/ReferenceSelectionCut.lean) checks that
junior R occurrences do not outvote a senior S occurrence, and exercises the refusal cut.
The [Figure 14 control](../validation/ring-chronology/Figure14Frozen.lean) checks explicit
absence at both bridgeheads on the all-out and in/out configurations. These are scoped controls;
they do not prove chemical completeness. These commands were documented without a fresh public
compilation during publication.

After preparing the selected full-path dependencies, the report fixture can be run in the same
bounded scope:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  lake env lean --run validation/ring-chronology/FullPathReport.lean
```

It checks R/S and refusal on two five-atom spiro inputs, and R/S, R/S and refusal on the three
ring carbons of 1-chloro-2-fluorocyclopropane, including deeper auxiliary publication.
The [cross-parent control](../validation/ring-chronology/Rule4bCrossParent.lean) separately checks
the reachable grouped/full-path discrepancy on its shared molecular file.

## Chemical counterexamples

The earlier public full-path profile failed two admitted chemical controls. The current raw API
repairs both. At the substituted carbon of 1-bromo-1-fluorocyclopropane, the tested zero, partial
and fully explicit H spellings now refuse. The all-explicit phosphorus/oxirane control now gives
carbon s/s and phosphorus R/S then S/R. These regression results do not establish universal
chemical completeness. [Public audit](../validation/ring-chronology/LocalRuleCoverage.lean) ·
[Hydrogen semantics](https://iupac.qmul.ac.uk/BlueBook/P9.html#92010201) ·
[Pyramidal phosphorus](https://iupac.qmul.ac.uk/BlueBook/P9.html#93030401)

After bounded preparation of the selected dependencies, replay with:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  lake env lean --run validation/ring-chronology/LocalRuleCoverage.lean --require-conformance
```

The strict flag checks the expected chemical outcomes. Other modes include `--inventory-report`
and `--signed-parent-widths`; the latter checks the mirror-related diphosphane control. The
pinned Jmol phosphorus replay uses
[PyramidalPhosphaneOxirane.spt](../validation/ring-chronology/PyramidalPhosphaneOxirane.spt) and
requires `PHOSPHANE_PASS sRS sSR`. Program agreement is separate from the chemical criterion.

## Graph and whole-report results

The general molecular-history theorems reconstruct constitutional priorities from the written
bonds and isotope records at every valid incident direction, including parent-facing edges and
ring closures. With a ready frozen table as input they reconstruct exact signed donor inventories
sphere by sphere. This general theorem does not independently derive that table from coordinates.
[Graph inventory](../TetraStereo/Engine/RingGraphHistoryInventory.lean) ·
[Deep constitutional comparison](../TetraStereo/Examples/RingDeepHistoryComparison.lean)

Whole-report theorems do derive the public rows from oriented volumes on four specified graphs,
for every admitted coordinate table and request list: paired cyclopropyl, cross-parent, decalin
and hexachlorocyclohexane. Requests preserve repeats and order; invalid IDs fail. These stronger
results retain their graph and admission hypotheses.
[Paired report](../TetraStereo/Examples/PairedCyclopropylPublic.lean) ·
[Cross-parent report](../TetraStereo/Examples/CrossParentAllAtoms.lean) ·
[Decalin report](../TetraStereo/Examples/DecalinPublicReport.lean) ·
[Hexachlorocyclohexane report](../TetraStereo/Examples/HexachlorocyclohexanePublicReport.lean)

The paired-cyclopropyl family has 64 ordered donor-triple pairs: 48 Rule 4b decisions,
eight complementary pairs reaching lowercase Rule 5 and eight identical-pair refusals.
The `--sparse-folded --paired-report FAMILY_SDF` mode of
[VS242PublicReport.lean](../validation/ring-chronology/VS242PublicReport.lean) checks all 25 rows
on each model and its explicit reflection (3,200 rows). Generate the pinned family SDF with
[check_paired_cyclopropyl_donors.py](../validation/ring-chronology/check_paired_cyclopropyl_donors.py)
with `--export-family FAMILY_SDF`. Family replay is executable evidence alongside the graph theorem.

After preparing selected dependencies with the bounded build helper, run the raw query driver
inside the same enforced aggregate memory scope as the preceding examples:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  lake env lean --run validation/ring-chronology/VS242PublicReport.lean
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  lake env lean --run validation/ring-chronology/VS242PublicReport.lean --vs262
```

The default input is the digest-checked `.cache/compounds_3d.sdf` prepared below.
The queries give R/S at published VS242 C36 and VS262 C27, respectively. Both published graphs
are acyclic. VS242 exercises a fifth-bit Rule 5 decision; VS262 exercises Figure 8's deeper
reference ranking. These checks do not certify all labels on either structure. Independent
Python/Jmol controls require Python 3 and the pinned Jmol/JDK inputs below.

## Rerooted Rule 1b distance

The public convention measures ring-duplicate origins from the original root. The alternative
`Engine.ringActiveOriginReportFromRaw?` measures from each active focus on the retained digraph.
On the admitted hydrogen-complete 13-atom spiro witness, the public API returns R/S and the
alternative S/R. Four auxiliary hands change, reversing one carbon-arm ordering at atom 0.
Pinned Centres with the same policy switch reproduces the reversal; Jmol returns the public R/S
on these synthetic coordinates. Which convention the chemical sources prescribe remains open.
[Raw witness](../validation/ring-chronology/OriginMetricSpiro.lean) ·
[Geometry](../validation/ring-chronology/OriginMetricSpiro.mol) ·
[Alternative evaluator](../TetraStereo/Engine/RingOriginMetricReport.lean)

After bounded dependency preparation, run `OriginMetricSpiro.lean` in the same enforced memory
scope used above, with no argument, `mirror`, or `trace`. The trace checks changed stored hands
and the ligand orders. The separate
[Centres replay](../validation/ring-chronology/CentresOriginMetricSpiro.java) uses the pinned
Centres core and the `CentresProbe`, `CentresOxaziridineRoot` and `CentresAuxiliaryDistance`
adapters. The [Jmol script](../validation/ring-chronology/OriginMetricSpiro.spt) reads the same
molecular file. The broader digest-checked `rule1b_reroot.py` replay requires Python 3, the pinned
Centres classes, a JDK and the Eclipse JDT batch compiler used by the setup script.

Lean proves sphere-store and raw-report equality on sufficient graph domains, including graphs
where deleting one edge leaves a forest. `ringOriginOrderCheckFromRaw?` checks a stronger
closure-origin order condition without computing descriptors. A failed sufficient criterion is
not evidence of differing descriptors. An actual raw mismatch has a causal witness at an auxiliary
occurrence with identical incoming stores and different local publications.
[Order check](../TetraStereo/Engine/RingOriginOrderRawCheck.lean) ·
[Causal theorem](../TetraStereo/Engine/RingOriginCausal.lean)

## Python and Jmol source controls

The [decalin Rule 5 replay](../validation/ring-chronology/check_decalin_rule5.py) takes three
paths in order: the authors’ 3D SDF, the Centres 1.0 executable jar and the release’s
`core/src/main/java/com/simolecule/centres/rules/Sort.java`. It checks their digests before
compiling an instrumented comparator with `javac`. The [fused-ligand](../validation/ring-chronology/CentresFusedLigands.java)
and [site-distance](../validation/ring-chronology/CentresSiteMetrics.java) probes require a
JDK 17 or later. The [fused Jmol replay](../validation/ring-chronology/check_fused_jmol.py)
uses the compiled adapter classpath and a separate JmolData 14.32.10 jar
(SHA-256 `d107d385c8f8fde2273faba125a99f7f81d3f48b8415b1811c83777d3d65e3c8`).
The [Rule 1b intervention patch](../validation/ring-chronology/centres-rule1b-distance.patch)
applies to the upstream Centres 1.0 core and CDK sources for comparisons between distance policies.

The Python controls require Python 3, a JDK providing `java` and `javac` with Java source-file
launch support, and the pinned binary, source archive and authors' dataset below. Run from the
public repository root. These are external Jmol replays and diagnostic source interventions;
they do not run Lean. The scripts verify input hashes and compile diagnostic overlays in
temporary directories. Preserve both Python scripts together because the VS300 script imports
the Figure 14 helper. The binary and source archive are Jmol 14.29.17 Maven artifacts; the
molecular data is from the pinned authors' CIP Validation Suite revision.

```sh
mkdir -p .cache/jmol-14.29.17
curl -fsSL https://repo.maven.apache.org/maven2/net/sourceforge/jmol/jmol/14.29.17/jmol-14.29.17.jar \
  -o .cache/jmol-14.29.17/jmol.jar
curl -fsSL https://repo.maven.apache.org/maven2/net/sourceforge/jmol/jmol/14.29.17/jmol-14.29.17-sources.jar \
  -o .cache/jmol-14.29.17/sources.jar
curl -fsSL https://raw.githubusercontent.com/CIPValidationSuite/ValidationSuite/6b9f9db46dadc6749da8234b05164e1e0fb413b9/compounds_3d.sdf \
  -o .cache/compounds_3d.sdf
python3 validation/ring-chronology/check_figure14_regeneration.py
python3 validation/ring-chronology/check_vs300_bond_order.py
```

The first script checks assignment/reassignment, cubane and Figure 14 interventions. The second
checks stock and diagnostic VS300 bond-record permutations, including a constructed single-bond
derivative. Its optional `--export-single-bond NEW_DIR` writes the four derivative molfiles into
a new directory for the separate [Lean admission and equality certificate](../validation/ring-chronology/VS300SingleAdmission.lean).
Published VS300 has multiple bonds and is outside the single-bond theorem domain. The derivative
has admitted graph/coordinates but no published target label; equality under bond-record order
does not determine its absolute descriptor. The controls isolate behavior of the pinned release,
not all implementations of auxiliary reassignment.
[Figure 14 script](../validation/ring-chronology/check_figure14_regeneration.py) ·
[VS300 script](../validation/ring-chronology/check_vs300_bond_order.py)

## Installing and running Centres

Use the pinned Lean toolchain and [bounded build instructions](../BUILDING.md). Inspect a selected
module's dependency plan before building it. For example, select
`TetraStereo.Engine.CentresRingMirror` for the two-geometry API. Compilation and runtime commands
must execute in an enforced aggregate memory scope; a per-process limit is insufficient.

The [setup script](../tools/centres10/setup.sh) needs a local Centres Git checkout containing
commit `aaed608ee1d917fcd5f72964d9ca6227bd790804`, the digest-matching Guava 13.0 JAR,
Python 3, a JVM, and the Eclipse JDT batch compiler at the path specified in the script.
It compiles and verifies the pinned classes into `.cache/centres10`.

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  bash tools/centres10/setup.sh /path/to/centres /path/to/guava-13.0.jar
```

The [CLI](../tools/centres10/analyze.lean) accepts JSON with `smiles`, `positions` (triples), and
optional `centers` (zero-based atom indices). Decimal coordinates become exact rationals.
By default all detected centres are configured. A duplicate-free ordered subset changes both
the requested report and the configurations supplying auxiliary descriptors.

After preparing the selected Lean dependencies, run each command inside the same enforced
memory scope, for example by prefixing it with the `systemd-run` options above:

```sh
lake env lean --run tools/centres10/analyze.lean input.json
lake env lean --run tools/centres10/analyze.lean input.json --save report.json
lake env lean --run tools/centres10/analyze.lean input.json --verify report.json
lake env lean --run tools/centres10/analyze.lean input.json --save-molecular source.json
lake env lean --run tools/centres10/analyze.lean input.json --verify-molecular source.json
lake env lean --run tools/centres10/analyze.lean input.json --mirror
lake env lean --run tools/centres10/analyze.lean input.json --verify-mirror original.json reflected.json
```

Saving requires a new file. Offline replay needs no Java. Receipts bind the pinned release,
molecular request, ordered centre inventory and handedness. Basic replay treats signed comparison
values as observations; molecular verification additionally derives and checks supported recursive
comparisons and auxiliary publications. A receipt alone does not authenticate its origin.
The live runner verifies compiled-class and dependency digests. These checks still rely on the
local launcher, toolchain, JVM and operating system.

## Controls and proof frontier

The [fluorospiro construction](../TetraStereo/Examples/CentresRingSpiroCasing.lean) exhibits an
atom-renumbering change from `S` to `s` in the pinned release, and a lowercase reflection conflict.
Its original and reflected spatial priority readings instead give uppercase `S` and `R`.
The [comparison-agreement construction](../TetraStereo/Examples/RingSourceComparisonAgreement.lean)
checks independent molecular witnesses for the affected comparisons and auxiliary publications.
The published dioxaspiro example is a separate coordinate control; the
[source checker](../TetraStereo/Engine/CentresSpiroSource.lean) handles its annotated centre.
These examples do not establish universal correctness of every priority order or recursive label.

The [grouped stereo machinery](../TetraStereo/Engine/RingGroupedStereo.lean) assembles molecular
child profiles with stage-specific priorities. The [comparison agreement interface](../TetraStereo/Engine/RingComparisonAgreement.lean)
connects independent two-geometry molecular evidence to signed rule answers and visible auxiliary
values. Coverage and agreement remain explicit proof obligations. The rebuilt whole-state and report theorem establishes equality for the grouped procedure.
The public full-path molecular report has its separate recursive source theorem and can disagree with
grouped Rule 4b traversal. The repaired public hydrogen-consensus profile still needs independent chemical justification of comparisons, reference selection, centre coverage and promotion decisions, including the rerooted Rule 1b choice above. At the original root, `RingRootReturn.rootByCount` skips Rule 6
when the root has fewer than three origin-zero duplicates. Its publication equals the grouped result
for every atom on admitted coordinates. [Evaluator and proof](../TetraStereo/Engine/RingRootReturn.lean) ·
[Molecular controls](../validation/ring-chronology/RootReturns.lean). See [ring status](../RING_STATUS.md) for the scoped theorem boundary.

The report validation driver `AuditReport.lean` imports the module generated by
`EmitReport.lean`. Generate that module first and place it on the Lean search path for audit.
The release regressions use numbered molecular records from the pinned Centres validation suite.
Supply the upstream fixture when running the full regression driver.
[Validation suite](https://github.com/SiMolecule/centres/blob/aaed608ee1d917fcd5f72964d9ca6227bd790804/core/src/test/resources/com/simolecule/centres/validate.smi)
· [Upstream licence](https://github.com/SiMolecule/centres/blob/aaed608ee1d917fcd5f72964d9ca6227bd790804/LICENSE)
