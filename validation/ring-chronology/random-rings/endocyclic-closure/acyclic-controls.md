# Which acyclic controls determine the priority at a ring return?

Ring-cis 1-octylcyclooctene and 1-decylcyclodecene give the same three outcomes when tested against acyclic analogues. The outcome depends on which bonds are preserved where the path reaches the far alkene carbon.

| Cap at the far carbon of the tested arm | Children at the first disputed sphere | Octyl and decyl controls, with the same cis reference pairing |
|---|---|---|
| Two H | H, H, H | E |
| Methyl and H | C, H, H | No E/Z. The complete substituent trees are isomorphic. |
| Terminal =CH₂ | C, C, H | Z |

The original carbon and its H remain in all three controls. The two H in the first row are the two *additional* hydrogens that replace the severed double bond. The decisive sphere is VIII for octyl and X for decyl. The =CH₂ control retains an actual double bond on the returned carbon. It gives Z in either serialization of the new focal bond. A ring-closure copy and a continuation through real carbon can have different descendants. In the saved branched cyclooctene the difference matters one sphere later. The ring itself gave E under endpoint ranking; its terminal =CH₂ control gave Z.

## How to make one comparison acyclic

Take two copies of the hydrogen-complete monocyclic monoalkene, with original axis p=q. Open that bond in each copy. Form p₀=q₁, with the four original exterior ligands in their measured relative positions. The two atoms with free valences are q₀ and p₁. Cap each independently. The resulting graph is a connected acyclic neutral hydrocarbon, so no path between ligands can return through a ring. The replay specifies only the relative alkene configuration. Coordinates for the newly added atoms are unnecessary. Ligand-tree isomorphism checks each tie independently of the CIP labeler.

The 56 archived input records gave 504 control graphs across the nine pairs of caps. RDKit 2025.09.6 agreed in both directions of the focal bond on all 504. Complete Lean Rule 1a keys independently checked 45 of these, including the original octyl, decyl, branched and two symmetric didecyl fixtures. Equal-cap controls on cis didecyl all gave Z, and even independently changing the caps at its two ends preserved Z. The trans didecyl controls likewise retained E. [Lean molecular replay](../../AcyclicReturn.lean) · [RDKit construction and isomorphism check](../../check_acyclic_return.py)

## Exact bound when both original pendants are straight alkyls

Let the ring size be r and the pendant lengths be L and M, both positive. Viewed from the L end of the acyclic control, H capping the far carbon preserves a continuous saturated chain of length r−1+M. Its comparison against the L-carbon pendant is exactly the comparison of those two lengths. A cap that adds a carbon entry gives at least two carbon entries at that row. This beats every straight alkyl, regardless of what follows. The same calculation with L and M interchanged applies at the other end.

Lean proves that **all independent cap choices preserve the ring-side assignment exactly when |L−M| ≤ r−2** in this Rule 1a profile family. At difference r−1, the longer-pendant end can become a genuine tie. At difference r or greater, it can reverse priority. The shorter-pendant end stays strict in both cases. The theorem allows arbitrary layers beyond the deciding carbon pair. The profile assumes that each original pendant and the intervening saturated exterior path remain intact. The original cyclic molecule still requires a rule for cutting or retaining the far endpoint. [Kernel-checked classification](../../../../TetraStereo/Engine/RingAlkeneReturnCaps.lean)

Additional RDKit tests covered ring sizes 8, 9 and 10, three shorter pendant lengths, four differences spanning the bound, and both choices of the longer end. Across the 72 source skeletons we tested all nine cap pairs, both reference geometries and both bond directions, for 2,592 readings. [Replay driver](../../check_acyclic_return.py)

## Source interpretation

independent review argued that the far atom is a real first encounter if duplication is defined by membership on the current path. Custer explicitly constructs the tree from a designated axis end and stops an exterior branch at a recurrence on its own ancestry. That favors the terminal =CH₂ control for the first distinguishing sphere in the two straight-chain fixtures. The Blue Book discusses cleaving the other attachments of a multidentate ligand when treating saturated rings. Neither the agreement of two written directions nor agreement with an unspecified acyclic control selects a convention. The three actual acyclic outcomes exhibit the latter limitation. The fresh endpoint prediction for ring-cis octyl remains Z under the stated path construction. [Custer, §2.2](https://match.pmf.kg.ac.rs/electronic_versions/Match21/match21_3-31.pdf#page=6) · [IUPAC P-92.1.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.1.4) · [Previous source adjudication](../cyclic-alkene-configuration/source-adjudication.md)

independent review agreed with the length bound and argued that the original alkene must retain the carbon duplicates from expanding a real far endpoint. The crucial premise is whether that endpoint is expanded when reached on the exterior path. Its carbon is seen in sphere r−1 and its children in sphere r. The octyl and decyl molecular keys distinguish these steps at spheres VII/VIII and IX/X respectively. The acyclic controls test the consequences of the premise while leaving its IUPAC authority open. [Molecular sphere proofs](../../EndocyclicClosure.lean)
