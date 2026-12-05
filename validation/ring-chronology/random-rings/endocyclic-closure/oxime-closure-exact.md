# When closure order determines the oxime arm comparison

The 25-atom two-chord oxime gives a molecular counterexample to testing only the two uniform distance conventions. On the saved coordinates each uniform convention gives seqTrans, and both give seqCis after reflection. Applying construction-root distance throughout arm 1 and auxiliary-root distance throughout arm 3 gives E on both geometries. Exchanging those choices gives Z on both. The full public query withholds the report on the original and its mirror. RDKit gives seqTrans/S and seqCis/R respectively. Agreement of the uniform conventions with RDKit therefore leaves a genuine dependency on how choices across arms are related. [Executable counterexample](../../CyclicOximeClosureConflict.lean) · Replay (private checkpoint; not distributed)

| Closure distance on arm 1 | Closure distance on arm 3 | Deciding rule | Original score / mirror score | Original bond / mirror bond |
| --- | --- | --- | --- | --- |
| Construction root | Construction root | 5 | −2 / +2 | seqTrans / seqCis |
| Construction root | Auxiliary root | 4b | −1 / −1 | E / E |
| Auxiliary root | Construction root | 4b | +1 / +1 | Z / Z |
| Auxiliary root | Auxiliary root | 5 | −2 / +2 | seqTrans / seqCis |

Across all 256 independent choices on the original geometry, 16 give seqTrans, 31 give E, and 31 give Z. All 256 have a readable native comparison. For the remaining 178 pairs, the bond decoder withholds a label. Of those, 176 reach Rule 4a and two reach Rule 4c. Even restricting the comparison to identically numbered variants on the two arms still gives all three bond labels. An enumeration index alone does not establish which occurrences should share a convention. [All 256 comparisons](../../CyclicOximeClosureConflict.lean)

For an oxime arm compiled under the construction-root and auxiliary-root distance conventions, the two occurrence trees may assign different local priority orders at several junctions. If their tree shapes and sibling ranks align, and their local orders differ at exactly *k* occurrences, Lean proves that there are exactly 2^k distinct mixed trees. Each one occurs once. A shape or rank mismatch gives an empty family. The unit counted is an occurrence in a rooted tree. Several occurrences can represent the same physical atom. [Counting and enumeration proofs](../../../../TetraStereo/Engine/RingOximeClosureExact.lean)

For two inhabited arms, the mixed reader succeeds precisely when every independent pair produces the same signed rule and score on the geometry and the same signed rule and score on its mirror. The raw-reader theorem additionally requires the constitutional tie, a source tree, successful arm compilation, and agreement across all imine-copy projections. If every legal comparison is readable, refusal is equivalent to the existence of two legal pairs with different readings. An empty family or an unreadable comparison is a separate reason to refuse. These statements characterize the implemented two-convention reader. Establishing which distance origin IUPAC requires for each disputed occurrence remains an external chemical question. [Reader and local-order semantics](../../../../TetraStereo/Engine/RingOximeClosureChoices.lean) · [Equivalence and refusal proofs](../../../../TetraStereo/Engine/RingOximeClosureExact.lean)

The six saved graphs use one rounded conformer per constitution and a reflected geometry. RDKit independently labels the C=N bond and opposite methine from these coordinates. The census counts trees in both projections on all six graphs. The two-chord regression additionally evaluates all 256 signed comparisons in the projection with the imine copy removed. The five other graphs have reference labels and verified order counts at this checkpoint. [Molecular census](../../CyclicOximeClosureCensus.lean) · [Coordinates and RDKit labels](oxime-multijunction.jsonl) · Checkpoint (private checkpoint; not distributed)

| Pendant graph | Disputed occurrences per arm | Distinct arm pairs per projection | RDKit C=N and methine | RDKit mirror |
| --- | ---: | ---: | --- | --- |
| two-fused | 5 | 1,024 | Z, S | Z, R |
| fused-bridged | 5 | 1,024 | Z, S | Z, R |
| two-chords | 4 | 256 | e, S | z, R |
| two-bridges | 4 | 256 | Z, S | Z, R |
| fused-and-bridge | 5 | 1,024 | Z, S | Z, R |
| two-cycles | 2 | 16 | E, S | E, R |

The census verifies both arms separately with and without the imine copy. The six graphs give 3,600 pairs in each projection, hence 7,200 indexed comparisons if both projections are enumerated. This count includes a pair once per projection. RDKit uses lowercase e and z for seqTrans and seqCis in this panel. [Two-projection census](../../CyclicOximeClosureCensus.lean)
