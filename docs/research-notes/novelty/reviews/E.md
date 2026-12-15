# E · From a molecular input to a complete report

A preliminary literature comparison. Verification labels refer to the original catalogue. See the [method and limits](../brief.md#how-to-use-this-review).

[All subjects](README.md) · [Findings](../brief.md)

Three kinds of evidence recur here. A source may state a chemical rule. A proof may establish that one specified machine obeys a mathematical relation or agrees with another machine. A versioned program may give a counterexample. The [Blue Book](https://iupac.qmul.ac.uk/BlueBook/P9.html) and [Hanson et al. (2018)](https://doi.org/10.1021/acs.jcim.8b00324) also have different authority. The latter explicitly present proposed modifications. The review below inspects statements and hypotheses in the public source. No fresh Lean build was run.

## E01

### An acyclic whole-report specification

**Catalogue claim**

For finite single-bond acyclic requests meeting the formal domain conditions, the actual centre inventory has no duplicates. Every detected centre has the specified final outcome including allowed failures of strict ranking. The specification uses the evaluator’s intermediate auxiliary descriptors.

Evidence in snapshot · Lean component

[LocalizedOrderedPhysicalMoleculeDomain.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeDomain.lean) · [LocalizedOrderedPhysicalMoleculeCorrectness.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeCorrectness.lean)

**Assessment** Formal specification and refinement.

The [digraph and auxiliary rules](https://iupac.qmul.ac.uk/BlueBook/P9.html#920103) supply the chemical context. The [actual graph domain](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeDomain.lean#L23) requires finite acyclic simple single bonds, constant formal charge, no localized double records, no proper branch transport between distinct slots at the distinguished root and calibrated canonical positions there. Every other detected centre meets the stated rigidity and coordinate hypotheses or has physical terminal twins. The [whole-report theorem](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeCorrectness.lean#L164) covers the duplicate-free detected inventory including absent assignments. Its declarative final relation uses the ordered evaluator's own intermediate auxiliary map. This makes the exact scope stronger than checking one given centre and leaves independent chemical justification of that map open. Compare the auxiliary map itself against judgments obtained independently from the chemical text.

Additional reference · [Hanson et al. Fig. 1](https://doi.org/10.1021/acs.jcim.8b00324)

**Next test**

Compare the auxiliary map itself against judgments obtained independently from the chemical text.

## E02

### All-ligand duplicate-mass cancellation

**Catalogue claim**

Rebuilding priorities with zero mass at ring duplicates preserves the three-way result on every admitted pair of directions. A tie is also preserved. This leaves the separate distance observer untouched.

Evidence in snapshot · Lean component

[RingZeroDuplicateMass.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingZeroDuplicateMass.lean) · [RingZeroMassReport.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingZeroMassReport.lean) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question)

**Assessment** Candidate comparison-invariance theorem.

[Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324) explicitly propose zero mass for duplicates, real isotope mass where specified and elemental atomic weight otherwise. The [all-direction comparison](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingZeroDuplicateMass.lean#L336) asks a different question. Keep the same atomic numbers, origin metric and real-atom lookup. Rebuild the branching priorities with ring closure masses set to zero. Every admitted pair of directions retains its three-way comparison, including nonwinning ligands, directions back toward a parent and ties. The keys need not be identical. [Report preservation](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingZeroMassReport.lean#L86) then carries this through the recursive calculation on the stated coordinate domain. Test multiple-bond duplicates and fractional atomic numbers separately before broadening the scope.

**Next test**

Test multiple-bond duplicates and fractional atomic numbers separately before broadening the scope.

## E03

### When promotion can be skipped

**Scope.** The source’s duplicate skip rule and an optional regeneration extension are separate decisions.

**Catalogue claim**

A simple path between root neighbours avoiding the root yields returning occurrences. At the original root, fewer than three origin-zero duplicates suffice to avoid promotion in the grouped procedure. An unresolved tie then gives a refusal.

Evidence in snapshot · Lean component

[RingRootReturnPath.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingRootReturnPath.lean) · [RingRootReturn.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingRootReturn.lean) · [RingPromotionCut.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingPromotionCut.lean)

**Assessment** Direct prior criterion with formal derivation.

[Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324) already state the fewer-than-three origin-zero duplicate shortcut. The [path construction](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingRootReturnPath.lean) turns a simple path between neighbours avoiding the root into directional returns. [Root-copy bounds](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingRootReturn.lean#L222) control the number of returning arms. Under the grouped procedure's [locality and tie conditions](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingPromotionCut.lean#L243), unresolved ties then refuse and ordinary decisions suffice. This is a sufficient cutoff at the original root with the specified prior auxiliaries. A general necessity result or a statement about all nested re-rootings would require further work. Check nested auxiliary roots independently and classify the cases at and above the threshold.

**Next test**

Check nested auxiliary roots independently and classify the cases at and above the threshold.

## E04

### Canonical words across equally ranked occurrences

**Catalogue claim**

Sorting a full sphere by entire path keys gives the same reference word under every legal ordering of equal keys, including across parents. A recursive derivation of the full-path report is independent of invoking the publication table.

Evidence in snapshot · Lean component

[RingFullPathReport.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingFullPathReport.lean) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#full-path-graph-derivation-and-recursive-report)

**Assessment** Prior ordering prescription with formal uniqueness proof.

[Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324) use previous ranks through Rule 4a and like/unlike relations along paths. Equally ranked nodes across parents can require sorting as one group. Once tied full keys emit equal bits, sorting within an equal-key block cannot change the word. The [word proof](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingFullPathPairs.lean) connects that elementary observation to these molecular keys. [Recursive publication](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingFullPathPublication.lean) uses deeper assignments visible from the prior store in a graph derivation. [Report existence and uniqueness](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingFullPathReport.lean#L40) extend to requested lists with repetitions on admitted coordinates. This last result concerns the full-path profile. Test which publication schedules and missing-hydrogen policies preserve the derivation.

**Next test**

Test which publication schedules and missing-hydrogen policies preserve the derivation.

## E05

### Replacing ordered paths by signed inventories

**Catalogue claim**

For applicable tied pairs in the public recursive store, reference populations agree with the four-list contest. Ordinary ties admit an unordered path-inventory characterization, and a separate evaluator reconstructs the whole report.

Evidence in snapshot · Lean component

[RingPopulationReport.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingPopulationReport.lean) · [RingStereoInventoryReport.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingStereoInventoryReport.lean)

**Assessment** Candidate equivalence and representation theorem.

[Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324) already compare lists from both R and S references on each side. The [population proof](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingPopulationReport.lean#L29) uses the deciding prefix to show that a strict majority supplies the maximal word. A balanced nonempty population admits both references and an empty population supplies no reference. The applicable comparison theorem is for ties through Rule 4a in the actual preceding publication store, including re-rooted views. The [ordinary tie test](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOrdinaryLigandInventory.lean#L100) needs the through-4c root type and multisets of signed paths **at each distance**. [Reconstruction](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingStereoInventoryReport.lean) covers strict outcomes as well. Totals of R and S alone lose the path information. Search for an equivalent multiset formulation in CIP implementations and check whether every retained field is necessary.

**Next test**

Search for an equivalent multiset formulation in CIP implementations and check whether every retained field is necessary.

## E06

### A parent-by-parent traversal can change an assignment

**Catalogue claim**

In the 41-atom case the same eight frozen auxiliaries produce an R/S outcome by grouped traversal and refusal by full-path traversal. A separate 48-atom comparison opposes a whole-population 5-to-4 vote to a per-parent majority.

Evidence in snapshot · Lean component + Finite evidence

[RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#full-path-graph-derivation-and-recursive-report) · [RingPopulationReport.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingPopulationReport.lean)

**Assessment** Candidate molecular counterexamples to shortcuts.

The [published examples](https://doi.org/10.1021/acs.jcim.8b00324) already address cross-parent reordering. The [41-atom replay](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/validation/ring-chronology/Rule4bCrossParent.lean) freezes the same eight auxiliaries. Parent grouping reads 1100 against 1010, resolving to R and to S under reflection. Full paths give 1100 on both sides under either reference and refusal. A [48-atom comparison](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/validation/ring-chronology/ReferenceVoteRing.lean) has SSS, RRS, RRS. Counting each occurrence gives S by 5 to 4 while counting each parent gives R by 2 to 1. A [separate 21-atom example](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/validation/ring-chronology/ReferenceSelectionCut.lean) tests priority of one senior S over two junior R. These address three distinct selection mistakes. Seek smaller frozen-store examples and compare them directly with VS242 and VS262.

**Next test**

Seek smaller frozen-store examples and compare them directly with VS242 and VS262.

## E07

### Consensus over uncertain hydrogen placements

**Catalogue claim**

Under the public model every placement must be admitted and yield the same requested report. One agreed refusal remains a successful row. Incompatible reports fail the outer request. The domain theorem also covers order and repetition of requested sites.

Evidence in snapshot · Lean component

[RingHydrogenReport.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingHydrogenReport.lean) · [RingHydrogenReportDomain.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingHydrogenReportDomain.lean)

**Assessment** Application of possible-world semantics with domain theorem.

[Certain-answer semantics](https://homepages.inf.ed.ac.uk/libkin/papers/ijcai15.pdf#page=1) provides a general precedent for reasoning over all completions. The [trigonal-pyramid rule](https://iupac.qmul.ac.uk/BlueBook/P9.html#93030401) concerns a low-priority phantom, separate from uncertainty about a real P–H bond. [Report consensus](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingHydrogenReport.lean#L134) requires successful preparation, valid original requested indices, admission of every enumerated orientation and agreement on the complete ordered output including repeated requests. A common refusal is a successful row. Conflicting reports fail the entire request. The [domain argument](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingHydrogenReportDomain.lean#L22) uses that the moved hydrogens are outside the tetrahedral ligand checks and relates outer failure to disagreement under the additional admission and index assumptions. Check completeness of the enumerated geometries relative to an independent model of missing hydrogens.

**Next test**

Check completeness of the enumerated geometries relative to an independent model of missing hydrogens.

## E08

### Bond-record permutation invariance

**Catalogue claim**

The public raw result is invariant under reordering bonds, through implicit hydrogen preparation and independent pyramidal placements. This is one precise input transformation. It does not settle arbitrary atom renumbering in other programs.

Evidence in snapshot · Lean component

[RingBondImplicitReport.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingBondImplicitReport.lean) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#runtime-and-coordinate-controls)

**Assessment** Formal transport for one input transformation.

Graph identity under reorderings is standard in [molecular graph comparison](https://link.springer.com/article/10.1186/s13321-023-00692-1). The [raw theorem](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingBondImplicitReport.lean#L98) holds atoms, recorded neighbour order, coordinates and requested IDs fixed, permutes bonds and covers malformed inputs as well. Its companion permits distinct neighbour tables under independent presentation and geometry admission hypotheses. The proof transports generated hydrogen identifiers and consensus across placements. The [bond-record discrepancy](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/papers/propellane-bridgehead-geometry.md) in three RDKit releases illustrates why that invariance needs to be checked separately for each implementation. Test simultaneous atom renumbering and neighbour-table transport with remapped coordinates and requests.

**Next test**

Test simultaneous atom renumbering and neighbour-table transport with remapped coordinates and requests.

## E09

### Metric independence from graph order

**Catalogue claim**

If removing one edge leaves a forest, the stated origin metrics agree on stores and reports under the domain assumptions. A stronger sufficient test uses the ordering of actual closure origins at eligible occurrences.

Evidence in snapshot · Lean component

[RingOriginOrderGraph.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOriginOrderGraph.lean) · [RingOriginMetricReport.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOriginMetricReport.lean)

**Assessment** Candidate graph and order sufficiency criteria.

[Rule 1b as proposed](https://doi.org/10.1021/acs.jcim.8b00324) distinguishes the sphere of a represented ring atom from the attachment of a multiple-bond duplicate. Changing the focus can alter which sphere is counted. [Deleting one edge to leave a forest](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOriginMetricReport.lean#L132) suffices for common origins on the required slices and agreement of stores and reports under the stated hypotheses. A [more general graph test](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOriginOrderGraph.lean#L82) uses preservation of order among relevant closure origins. A failed test is inconclusive. Even distinct stores can leave a constitutionally decided root unchanged. A [published target in P-93.6](https://iupac.qmul.ac.uk/BlueBook/P9.html#9306) need not specify every intermediate read. Classify the smallest graphs failing the order condition and test when actual root outcomes first diverge.

**Next test**

Classify the smallest graphs failing the order condition and test when actual root outcomes first diverge.

## E10

### A single change can witness disagreement

**Catalogue claim**

A raw report difference implies a pivotal occurrence with identical incoming stores. A strict constitutional root is insulated. A 13-atom example isolates exactly two relevant occurrences among twelve, across all 4,096 policies.

Evidence in snapshot · Lean component + Finite evidence

[RingOriginCausal.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOriginCausal.lean) · [RingOriginTwinStore.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOriginTwinStore.lean) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question)

**Assessment** General pivotality plus a candidate schedule-specific theorem.

An adjacent change along a Boolean cube path is standard [pivotality](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf#page=46). [Causality under contingencies](https://www.vldb.org/pvldb/vol4/p34-meliou.pdf#page=3) is a useful comparison. The [schedule theorem](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOriginCausal.lean#L90) obtains identical incoming stores for an affected publication and a changed result on a full rerun. The single switch may be between hybrid policies. [Strict constitutional decisions](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/RingOriginTwinStore.lean) are immune. The [13-atom example](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/validation/ring-chronology/OriginMetricSpiro.lean#L102) tests all 4,096 policies on twelve eligible occurrences. S occurs exactly when the active metric is chosen at 0–1–3 or 0–5–7 or both. Otherwise R occurs. Characterize when a switch can be made starting from the original policy alone and identify interacting dependencies.

**Next test**

Characterize when a switch can be made starting from the original policy alone and identify interacting dependencies.

## E11

### Casing can depend on numbering

**Catalogue claim**

A neutral fluorospiro example switches uppercase S to lowercase s under renumbering in the pinned release. Reflection takes the corresponding cases to R and r. The independent calculation keeps the spatial hand classification consistent.

Evidence in snapshot · Lean component + Finite evidence

[CentresRingSpiroCasing.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Examples/CentresRingSpiroCasing.lean) · [RingSourceComparisonAgreement.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Examples/RingSourceComparisonAgreement.lean) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#runtime-and-coordinate-controls)

**Assessment** Versioned software counterexample and independent geometric check.

The [lowercase reflection convention](https://iupac.qmul.ac.uk/BlueBook/P9.html#91020101) and [spiro pairing rule](https://iupac.qmul.ac.uk/BlueBook/P9.html#93050302) are prior. The [Centres 1.0 witness](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Examples/CentresRingSpiroCasing.lean#L75) exchanges carbons 0 and 3 with every coordinate and bond transported. The two orders are [1,3,2,4] and [0,1,4,2], with doubled-comparison counts 2 and 1 and outcomes S and s. Their mirror orders [2,4,1,3] and [2,4,1,0] give R and r with unchanged respective counts.

We independently enumerated all 24 permutations in each of the four coordinate presentations. Order peripheral ligands as F, peripheral carbon partner, spiro root, H. Subtract the fourth position from the first three and take the determinant of those rows. Peripheral absolute volumes in this convention are 14. Keep R,R,S,S with bonds from first to third and second to fourth. Two orders survive per presentation, including each recorded order. Both determinants are +16 in each original numbering and −16 in each reflection, hence S/S and R/R. This check used integer coordinates from the declaration. It did not rerun Java. Look for an earlier published issue with the same count mechanism and replay the fixture on subsequent releases.

**Next test**

Look for an earlier published issue with the same count mechanism and replay the fixture on subsequent releases.

## E12

### Tracing disagreement to a regenerated auxiliary

**Catalogue claim**

Comparing the matched frozen and regenerated procedures yields a necessary downstream witness for disagreement. This concerns the named algorithms and preserves the separation between source equations and chemical approval.

Evidence in snapshot · Lean component

[LocalizedChemicalRingExactCertificate.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/LocalizedChemicalRingExactCertificate.lean) · [LocalizedChemicalRingFrozenExecution.lean](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/LocalizedChemicalRingFrozenExecution.lean) · [RING_STATUS.md](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/RING_STATUS.md#established-connections)

**Assessment** Candidate dependency theorem for a matched algorithm pair.

[Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324) discuss auxiliary recalculation and explicitly withhold a recommendation about the extension. A [unique equation-based interpretation](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/LocalizedChemicalRingExactCertificate.lean) under calibrated admission lets the [matched control](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/LocalizedChemicalRingFrozenExecution.lean) fix the auxiliary store while sharing the frame and promotion scopes. [The disagreement theorem](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/TetraStereo/Engine/LocalizedChemicalRingChronologyCertificate.lean#L35) requires a selected atom, a root or descendant query and an original or mirror comparison where a promotion reading changes and a strictly deeper auxiliary changes under that mark. The implication is necessary only. The control does not model every choice in the historical release. Distinguish necessary from sufficient changes by constructing examples where a changed deeper descriptor cancels at the root.

**Next test**

Distinguish necessary from sufficient changes by constructing examples where a changed deeper descriptor cancels at the root.
