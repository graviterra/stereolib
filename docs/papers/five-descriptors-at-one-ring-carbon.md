# One fixed tetrahedral hand can give all five descriptor outcomes

Consider 1,2,3,4,5-pentachlorocyclopentane with one H and one Cl at each ring carbon. Number the ring sites 0 through 4 and keep **the orientations at both 0 and 2 fixed**. Depending on the other three orientations, site 0 can receive **R, S, r, s, or no descriptor**. There is no change of connectivity, substituent identity or local tetrahedral order at site 0. These are different completions of a partially specified stereochemical structure, not competing readings of one fully specified isomer.

In the cyclic frame (previous carbon, next carbon, Cl, H), write 0 for counterclockwise and 1 for clockwise (viewed with the fourth ligand away). Every possible completion is in the table. Each outcome was also read from an explicit molecule with RDKit's CIP labeller.

| Frame word at sites 0–4 | Site 0 | Frame word at sites 0–4 | Site 0 |
|---|---|---|---|
| 00000 | s | 01000 | S |
| 00001 | R | 01001 | r |
| 00010 | R | 01010 | none |
| 00011 | none | 01011 | S |

The partially marked input can be used directly. From the repository root with `PYTHONPATH=tools` and RDKit installed:

```python
from rdkit import Chem
from partial_branched_ring_stereo import count_ring_descriptors

mol = Chem.MolFromSmiles("[C@H]1(Cl)C(Cl)[C@H](Cl)C(Cl)C1Cl", sanitize=False)
Chem.SanitizeMol(mol)
assert count_ring_descriptors(mol)[0] == {"R": 2, "S": 2, "r": 1, "s": 1, None: 2}
```

The zero-based atom index 0 in this SMILES is ring site 0. The explicit sanitization step keeps the supplied tetrahedral marks as the constraints for the completion calculation.

The distinction is chemical. Uppercase arises when a like/unlike auxiliary pair distinguishes the ring directions under Rule 4b. Lowercase arises when those comparisons tie and Rule 5 distinguishes enantiomorphic arms. In the remaining cases the two directions are equivalent. The focus's given frame exists in every completion, including the ones for which no CIP descriptor is assigned.

## Exact counts for a homogeneous ring

Take the analogous cycle of *n* ordinary CHCl sites, with *n* ≥ 3. Fix the frame parity at site 0 and range over every one of the 2ⁿ⁻¹ indexed assignments at the other sites. Counts refer to mapped configurations before identifying rotations or reflections. They are not populations of conformers.

| Ring size | Number giving each of R, S | Number giving each of r, s | Number giving no descriptor |
|---|---:|---:|---:|
| odd, *n* = 2*m* + 1 | (2²ᵐ − 2ᵐ⁺¹)/2 | 2ᵐ⁻¹ | 2ᵐ |
| even, *n* = 2*m* | (2²ᵐ⁻¹ − 2ᵐ)/2 | 2ᵐ⁻¹ | 0 |

For example, the 16 assignments of the other sites of a pentagon give four R, four S, two r, two s and four absences. Every odd ring of at least five has all five possibilities. A triangle permits only r, s and absence. Every even ring of at least four permits both uppercase and both lowercase letters.

**Proof.** The physical ring directions tie by constitution. In the digraph rooted at site 0 each arm terminates in a duplicate of that site. At every real occurrence away from the centre the inward direction outranks the outward one, since the outward path meets its terminal duplicate sooner. Chlorine ranks first and H last. Consequently the auxiliary at distance *d* in the positive direction reads the local hand at *d* with one sign convention, and the auxiliary in the negative direction reads the hand at −*d* with the opposite convention. This is the occurrence-specific [cycloalkane calculation](halocycloalkane-priority.md) from the [IUPAC ring and auxiliary rules](https://iupac.qmul.ac.uk/BlueBook/P9.html).

Let the two nearest auxiliaries be the respective references. At distance *d* the two arms give the same like/unlike result precisely when the XOR of the physical hand bits at *d* and −*d* equals the corresponding XOR at distance 1. Thus the entire comparison ties under Rule 4b exactly when that XOR is constant over all nonzero distances.

If the constant is zero, the physical parities come in equal mirror pairs. Corresponding auxiliaries are opposite, so Rule 5 assigns a lowercase letter. Complementing every nonfocus bit exchanges r and s. If the constant is one, the physical parities come in opposite mirror pairs. All corresponding auxiliaries then agree and the focus receives no descriptor. This is impossible at the antipode of an even ring because it is one physical site. All other words have a first unequal like/unlike comparison; exchanging the order of the nonfocus bits by the permutation *d* ↔ −*d* reverses the winner at that first difference and pairs R with S. Counting the freely chosen members of the mirror pairs (and, for even sizes, the independent antipodal bit in the zero-constant case) gives the table.

**Minimality within the carbon-monocycle domain with constitutionally stereo-free branches.** With two missing binary hands there are at most four completions. Thus three is the minimum number of unknown binary hands that can give all five outcomes. A triangle with a fixed focus has only two other sites. On a four-membered ring both paths must tie constitutionally for a lowercase letter or an absence to occur. If the opposite carbon has two identical side branches, at most two nonfocus hands remain. If its side branches differ, its two auxiliary occurrences have opposite handedness: the reflection matches the side branches and exchanges the inward and outward ring directions. The two auxiliary sequences then cannot be identical. Absence is impossible at a focus with distinct sides. Equal sides at the focus force absence in every completion. This leaves the pentagon as the first ring size in the [specified domain](branched-cycloalkane-stereo.md) to realize all five outcomes at a single fixed frame.

The [uniform-ring replay](../../validation/ring-chronology/check_five_ring_descriptors.py) reads full RDKit graphs and checks the five-site table and the count formulas. The [general calculation](partial-branched-ring-stereo.md) uses linear equations over two elements for arbitrary allowed branch patterns and partially specified hands. Exact counts from the general algorithm also match the closed forms on 33- and 34-site rings, with either the focus fixed or all sites unspecified. The five-site claim requires no assumption about the presence or absence of database entries for these stereoisomers.
