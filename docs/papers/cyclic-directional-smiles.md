# When two explicit hydrogens suffice to specify a conjugated ring

The OpenSMILES specification uses cyclooctatetraene to illustrate a conflict. Reversing a single cis arrangement can make the traversal directions on ring bonds inconsistent at closure. The specification already suggests writing hydrogen atoms explicitly. Here is an exact criterion for when that remedy works, and the minimum number of explicit hydrogen atoms it requires. [OpenSMILES, “Atom-based Double Bond Configuration”](https://opensmiles.org/opensmiles.html) · [Specification source with the cyclooctatetraene example](https://github.com/opensmiles/OpenSMILES/blob/master/opensmiles.asciidoc)

Consider one unsubstituted ring with alternating single and double bonds in a fixed Kekulé drawing. Each site is CH or a neutral two-coordinate nitrogen without hydrogen. At each double bond, cis and trans refer to its two **ring continuations**. Every double bond must be explicitly specified, using only ordinary directional single bonds. Implicit conformational assumptions, aromatic equivalences, alternative tautomers and extended syntax are outside the question.

| Desired arrangements | Exact minimum |
|---|---|
| Even number of cis frames | No explicit hydrogen |
| Odd number, with a ring **single** bond joining two CH sites | Two explicit hydrogens, one on each end of that single bond |
| Odd number, without such a single bond | Impossible in this notation on the stated structure |

**Proof.** Traverse the ring. A trans frame preserves the slash sign across the double bond, and a cis frame reverses it. With every single bond marked, the last sign must equal the first. This happens exactly when the cis count is even. If the count is odd, some ring single bond must therefore have no mark. Both endpoints of that omitted bond still need a reference for their respective double bonds. Each endpoint must have a hydrogen and must write its bond direction explicitly. Conversely, leave any such CH–CH single bond unmarked, mark both H bonds, and propagate directions along the remaining open path. Its ends are now independent. Additional hydrogen marks on already directed ends cannot remove an inconsistency because their local signs are forced. [Lean proof in the traversal model](../../validation/ring-chronology/CyclicDirectionalSmiles.lean)

For the eight-carbon skeleton, one trans and three cis ring continuations can be written as `[H]\C1=C\C=C/C=C\C=C1/[H]`. The hydrogens are ordinary hydrogen atoms with no isotope specification. For the alternating sequence `C1=NC=NC=NC=N1`, every ring single bond touches a hydrogen-free nitrogen. The same frame pattern has no fully directional spelling in the specified notation. These are tests of a fixed-bond structure representation. No existence or lifetime of a particular strained isomer follows from a string.

For all 256 indexed C/N patterns on eight sites and all 16 frame settings, exhaustive direction search gave 2,048 cases requiring no explicit H, 1,400 requiring two, and 648 impossible. A second implementation read every emitted molecule with RDKit before aromatization, checked each ring-carrier relation and counted the actual explicit hydrogens. Additional six-, ten-, twelve- and fourteen-membered controls passed. The generator writes an indexed traversal and can rotate the start to the required CH–CH cut. [Generator](../../tools/cyclic_polyene_smiles.py) · [Search and independent bond-stereo readback](../../validation/ring-chronology/check_cyclic_polyene_smiles.py)

```sh
python3 tools/cyclic_polyene_smiles.py CCCCCCCC ccct
python3 validation/ring-chronology/check_cyclic_polyene_smiles.py
```
