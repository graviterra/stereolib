# What reversing one double-bond record measures

Ring-cis 1-octylcyclooctene has the same molecular graph, tetrahedral tags and planar reference pairing when its C=C record is written in reverse. In RDKit 2025.09.6, writing atom 13 first gives Z; writing atom 7 first gives E. Both runs rank ring atom 17 first at endpoint 7. At endpoint 13 the senior ligand changes from ring atom 24 to octyl atom 34. This is a failure of representation invariance for a single physical configuration. It can be reproduced after removing all coordinates and specifying the same physical planar frame in both inputs.

In the endocyclic donor panel, seed 76191 gives Z when 0 is written first and E when 1 is written first. The recorded seniors, always reported in the same physical endpoint order, change from (8,13) to (8,7). On these coordinates the Lean trace places the change at Rule 4b. Reversing the original C=C record interchanges which end sees a fresh construction and which sees a partner-entered exterior path. The published version of the labeler retrieves both nodes from one digraph, sorts one end, and changes the root of that digraph to sort the second end. [Pinned RDKit implementation](https://github.com/rdkit/rdkit/blob/Release_2025_09_6/Code/GraphMol/CIPLabeler/configs/Sp2Bond.cpp#L72-L150)

## Recovering both symmetric comparisons

Run both bond directions and retain the physical senior atom numbers, normalized to one endpoint order. Assemble the two seniors measured at their respective starting ends to obtain the fresh/fresh comparison. Assemble the two measured at the other ends to obtain the entered/entered comparison. Read the physical side pairing and repeat the senior selection on the reflected geometry to determine casing. This diagnostic is available when the labeler supplies both pairs of senior atoms. It is conditional on the underlying endpoint comparisons.

| Saved geometry | First endpoint starts | Second endpoint starts | Both fresh | Both entered |
|---|---|---|---|---|
| Ring-cis octyl | Z | E | Z | E |
| Endocyclic donor 76191 | Z | E | E | Z |
| Ring-cis didecyl | E | E | Z | Z |
| Ring-trans didecyl | Z | Z | E | E |

The first two rows directly show why the orientation-ordered pair (Z,E) cannot identify the independent-end assignment. The last two show why matching descriptors in both directions can conceal two reversals. The saved didecyl graphs have an endpoint-exchange permutation. It carries the ring arm at one end into the ring arm at the other, and likewise for the alkyl arms. Consequently any strict ranking respecting this symmetry selects the same kind of arm at both ends. The planar descriptor follows the ring-cis or ring-trans arrangement in these controls. [Exchange controls](README.md)

Lean proves that two mixed-root descriptors agree exactly when the two endpoints change their senior choices in the same way in both the original and reflected geometries. It also proves that three assigned route combinations force the fourth to resolve and determine its label. Abstractly any pair of mixed descriptors is compatible with any proposed fresh descriptor. The latter is an information statement about endpoint choices; the table supplies specific molecular realizations. [Proofs](../../../../TetraStereo/Engine/RingDonorRoutes.lean)

## Source interpretation

independent review favored a fresh digraph at each endpoint. P-92.1.4 gives a construction from the stereogenic unit's core. P-92.1.4.1 concerns acyclic molecules, and P-92.1.4.3 specifies how to open a multidentate ligand in its treatment of saturated rings. The example in P-92.4.2.2 does not route an exterior path from one alkene carbon to the opposite one. Those passages alone do not decide how to handle that return in the octyl fixture. [IUPAC Blue Book P-92](https://iupac.qmul.ac.uk/BlueBook/P9.html#920104)

Custer's printed p. 8 starts the construction at a designated end of the axis and expands its neighboring atoms. On pp. 12–13 he discusses rerooting for subsidiary descriptors and assigns the primary planar descriptor from the two end priorities. Rebuilding from each designated end gives the fresh column. This is an inference about completing the two end rankings. I did not find an explicit instruction in those passages demanding a rebuild or fixing an alkene-end convention for all IUPAC names. The record-order test rules out a single orientation-sensitive assignment on the distinguishing inputs. Accepting one universal replacement still requires a normative argument. [Custer, §2.2](https://match.pmf.kg.ac.rs/electronic_versions/Match21/match21_3-31.pdf#page=6) · [Earlier comparison with the published digraph](../cyclic-alkene-configuration/source-adjudication.md)

The executable comparison covers all eight archived donor panels, the octyl witness and both symmetric didecyl controls. The Python replay reports the two raw descriptors, the selected physical atoms, both native 3D labels and the reconstructed symmetric comparisons. The Lean replay computes the four descriptors directly from coordinates and route-specific ligand patterns. Both follow the original physical atom numbering. [RDKit replay](../../check_bond_orientation.py) · [Lean replay](../../BondOrientation.lean)


In this replay the two implementations identified exactly the same 18 direction-sensitive geometries out of 342. On all six output fields there were 170 assigned agreements and 88 joint refusals. Lean alone assigned 72, RDKit alone assigned eight, and they assigned opposite descriptors in four. The last four are two dependent-donor samples and their reflections. Their disagreements persisted in both bond orientations. All 192 applicable independent signed-volume checks agreed with the fresh Lean assignments.
