# Which isotope labels reverse an alkene descriptor without changing its geometry?

Marshall and Lewellyn isolated 13c and 13t, compounds with two identical ten-methylene bridges spanning one double bond. They observed that ordinary *E/Z* fails to distinguish the unlabelled pair. Their structures suggest a question with a definite answer. If we hold either geometry fixed and replace any subset of the bridge carbons with carbon-13, which isotopic patterns give *E*, which give *Z*, and which leave the bridges tied? [Marshall and Lewellyn (1977), especially footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) · [Experimental background and previous computational controls](betweenanene-bridge-stereochemistry.md)

## The first difference from each end determines the answer

Consider two internally disjoint, unbranched bridges of the same length, each containing *n* methylene groups between the alkene carbons. Number positions 1 through *n* on **both** bridges from the same end. Each bridge carbon is either ¹²C or ¹³C. All hydrogens are equivalent in isotope, and the only multiple bond is the common C=C. The statement concerns the descriptor of a specified local geometry wherever it is realized.

1. If the two isotope patterns match at every position, the two ligands at each end tie under constitutional and isotope ranking.
2. Otherwise, find the **first and last positions where the bridges differ**. At each of those positions, record which bridge has ¹³C. If both marks favour the same bridge, bridge-cis gives *Z* and bridge-trans gives *E*.
3. If the two marks favour different bridges, bridge-cis gives *E* and bridge-trans gives *Z*. Isotopes between those positions can be changed freely while those two differences persist.

**Proof.** Ignoring isotope mass, exchanging the entire bridges fixes both alkene carbons and preserves bond orders and duplicate-node origins. Constitutional comparisons therefore tie. From either end, at distance *d* along either exterior bridge, for 1 ≤ *d* ≤ *n*, there is exactly one continuing carbon path. Any other atoms reached within that branch before the far alkene carbon are terminal hydrogens. The far alkene carbon is *n* + 1 bonds away along the bridge. Hence the first isotope difference lies before any return to that carbon. At its first differing sphere each end selects the bridge containing ¹³C by Sequence Rule 2. The two ends traverse the position list in opposite directions, so they select at the first and last differences respectively. Selecting the same bridge reads its physical disposition directly. Selecting different bridges exchanges the chosen attachment at exactly one end and reverses the letter. When the patterns are identical, the exchange of bridges preserves the isotope labels too. [IUPAC Blue Book, Sequence Rule 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203) · [Assignment from the two senior ligands](https://iupac.qmul.ac.uk/BlueBook/P9.html#920401)

## How many labels make a bridge-cis geometry E?

Start with all bridge carbons as ¹²C and hold the bridge-cis geometry fixed. The parent has tied bridges. One ¹³C anywhere yields *Z*. **For bridges of length at least two, two labels are necessary and sufficient to obtain E.** Put one on each bridge at different numbered positions. If each bridge contains just one methylene, choosing different positions is impossible and no isotope pattern selects opposite bridges. On the [10.10] skeleton, label positions 4 and 7 on different bridges. One end selects the bridge labelled at 4, the other selects the bridge labelled at 7. Moving the second label to position 4 restores the tie. Moving it onto the first bridge at position 7 restores *Z*. The same three choices on the bridge-trans geometry give *Z*, a tie, and *E*, respectively. Of the 190 ways to place exactly two labels on numbered sites of [10.10], 90 select the same bridge at both ends, 90 select opposite bridges, and 10 leave a tie. These are predictions about assignments on specified structures.

## Complete enumeration for the Marshall–Lewellyn skeleton

| Priority outcome | Numbered isotope patterns | Distinct patterns under skeleton symmetry | 13c geometry | 13t geometry |
| --- | ---: | ---: | --- | --- |
| Same bridge senior at both ends | 528,896 | 132,472 | Z | E |
| Different bridges senior at the two ends | 518,656 | 129,912 | E | Z |
| Tied bridges | 1,024 | 528 | Tied | Tied |
| Total | 1,048,576 | 262,912 | | |

For length *n*, there are 4ⁿ numbered patterns. Of these, 2ⁿ match everywhere and *n*·2ⁿ differ in exactly one position. All single differences favour the same bridge at both ends. Among patterns with at least two differences, exchanging the two isotopes at the last difference pairs every same-bridge result with an opposite-bridge result. This counts the three outcomes for any length.

The symmetry count identifies patterns related by exchanging bridges, reversing both sequences together, or both. These are all the carbon skeleton symmetries because the unique double bond fixes the pair of endpoints and each exterior chain is a simple path. The count is of constitutional isotope patterns for a specified bridge disposition. It does not count conformers or individual enantiomers. [Bridge-disposition symmetry model](../../TetraStereo/Engine/RingBridgeDisposition.lean)

We enumerated the numbered patterns by comparing the two isotope strings from each end. We also assigned the double bond directly with RDKit 2025.09.6 on one molecular representative of every symmetry class in each of the two geometries. All 525,824 molecular results agreed with the prediction, including the expected ties. The proof covers every bridge length in the stated family. An independent count, averaging the patterns fixed by the four skeleton symmetries separately for each priority outcome, reproduced all three symmetry-reduced counts. [Earlier molecular tests](../../validation/ring-chronology/BetweenaneneReplay.lean)

## Historical and mathematical precedents

Cahn, Ingold and Prelog described the hypothetical trans-doubly bridged ethylene in 1966, structure **57**. They assigned its planar chirality and explained why choosing any of four equivalent pilot atoms gives the same hand. Marshall and Lewellyn isolated the [10.10] pair in 1977 and explicitly discussed the limitation of ordinary *E/Z* for equal bridges. Nakazaki and Yamamoto documented independent work on trans-doubly bridged ethylenes. Nakazaki, Yamamoto and Naemura later used *E/Z* terminology for these geometries, including the [8.8] series. That historical usage matters when reading names. It supplies no isotope-based priority comparison for the unlabelled bridges. [Cahn, Ingold and Prelog (1966), structure 57](https://doi.org/10.1002/anie.196603851) · [Marshall and Lewellyn (1977), footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) · [Nakazaki and Yamamoto (1981)](https://doi.org/10.5059/yukigoseikyokaishi.39.624) · [Nakazaki, Yamamoto and Naemura (1984), §IV.2](https://doi.org/10.1007/3-540-13569-3_1)

The count of numbered patterns has an exact mathematical precedent. Encode ¹²C and ¹³C as 0 and 1 and read the two bridges as fixed-length binary integers. Reading them from the other end reverses their bits. Two distinct words select opposite bridges precisely when reversing the bits reverses the ordering of the integers. Such a pair is an *inversion* of the bit-reversal permutation. For *k* = 2ⁿ, Mohammad M. Mansour gives *k*(*k* − *n* − 1)/4 inversions. Each inversion has two assignments to numbered bridges. Thus for *n* = 10 the published formula gives 259,328 inversions and **518,656 opposite-bridge patterns**. The other numbered counts follow from the 1,024 ties and the total. [Mansour (2014), Lemma 22, eq. 52](https://arxiv.org/pdf/1410.4954#page=13)

**Scope of the priority search.** We searched by “betweenanene”, “trans-doubly bridged ethylenes”, the bicyclo[10.10.0] name, carbon-13 labelling, isotopomers, *E/Z* and bit-reversal inversions. The OpenAlex forward-citation query for Marshall and Lewellyn returned 28 titles, 12 with indexed abstracts. We also inspected the primary passages cited above. We located no explicit chemical treatment mapping arbitrary bridge-carbon isotope patterns to this first-and-last comparison. Index coverage and full-text access were incomplete. The contribution supported here is the application of ordinary CIP isotope priority to this family, the identification of its bit-reversal count, and the reproducible [10.10] benchmark. A claim of first publication would require further evidence. [OpenAlex citation query](https://api.openalex.org/works?filter=cites:W3005118450&per_page=100) · [IUPAC Sequence Rule 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203)

<details>
<summary>Reproduce the enumeration with Python and RDKit 2025.09.6</summary>

Run the following with the pinned RDKit environment. The first loop checks the two-ended string comparison against the first/last difference formula for every indexed pattern. The final loop builds isotope-labelled molecules and reads the descriptor returned by RDKit.

```python
from collections import Counter
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

def observation(a, b):
    diff = a ^ b
    if not diff:
        return 'tie'
    left = diff & -diff
    right = 1 << (diff.bit_length() - 1)
    return 'same' if bool(a & left) == bool(a & right) else 'opposite'

n = 10
words = [format(i, '010b') for i in range(1 << n)]
counts = Counter()
for a, u in enumerate(words):
    for b, v in enumerate(words):
        result = 'tie' if u == v else 'same' if (u > v) == (u[::-1] > v[::-1]) else 'opposite'
        assert result == observation(a,b)
        counts[result] += 1
print('indexed patterns', counts, flush=True)

# First endpoint is atom 10. Each atom list follows one exterior bridge away from it.
atoms_a, atoms_b = list(range(9,-1,-1)), list(range(21,11,-1))
reverse = [int(word[::-1], 2) for word in words]
cases = []
for a in range(1024):
    for b in range(a, 1024):
        if (a, b) <= tuple(sorted((reverse[a], reverse[b]))):
            cases.append(a + (b << 10))
print("constitution classes", Counter(observation(x & 1023, x >> 10) for x in cases), flush=True)
for geometry, slash in [('cis',chr(92)), ('trans','/')]:
    base = Chem.MolFromSmiles('C1CCCCCCCCC/C2=C'+slash+'1CCCCCCCCCC2', sanitize=False)
    Chem.SanitizeMol(base)
    Chem.SetBondStereoFromDirections(base)
    axis = next(bond for bond in base.GetBonds() if bond.GetBondType() == Chem.BondType.DOUBLE)
    for path in (atoms_a,atoms_b):
        full = [axis.GetBeginAtomIdx(), *path, axis.GetEndAtomIdx()]
        assert all(base.GetBondBetweenAtoms(i,j) for i,j in zip(full,full[1:]))
    for x in sorted(cases):
        a, b = x & 1023, x >> 10
        mol = Chem.Mol(base)
        for i, atom in enumerate(atoms_a+atoms_b):
            mol.GetAtomWithIdx(atom).SetIsotope(12 + ((x >> i) & 1))
        rdCIPLabeler.AssignCIPLabels(mol)
        bond = mol.GetBondWithIdx(axis.GetIdx())
        got = bond.GetProp('_CIPCode') if bond.HasProp('_CIPCode') else 'tie'
        result = observation(a,b)
        expected = 'tie' if result == 'tie' else 'Z' if (geometry == 'cis') == (result == 'same') else 'E'
        assert got == expected, (geometry,a,b,got,expected)
print(rdBase.rdkitVersion, len(cases), "patterns verified in both geometries")
```

</details>
