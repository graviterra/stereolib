# How far does a glycosyl prefix reach?

Three public N-glycan records contain a computed systematic name that specifies the opposite anomer from the record's structure at one or two sites. Could that be legitimate because the letter sits inside a substituent prefix? Two public mannotriose controls let us answer site by site. Each contains the corresponding short sequence of sugars, has the same local arrangement at all five stereocenters of the middle sugar, and gives **R** at its anomeric carbon. The priority comparison terminates after four bonds in both the trisaccharide and the larger glycan. Extending either molecule beyond those atoms cannot account for the larger names' **S**.

## Locants and priorities

[Blue Book P-91.3](https://iupac.qmul.ac.uk/BlueBook/P9.html#9103) places the descriptors of a substituent at the front of its prefix, with the locants belonging to that prefix. [P-92.1.2.1](https://iupac.qmul.ac.uk/BlueBook/P9.html#92010201) and [P-92.1.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#920104) derive the priority order by rooting a molecular digraph at the stereogenic unit. These are different operations. The descriptor in `(2R,…)-…oxan-2-yl` refers to position 2 in that oxane, which here is carbohydrate C1. One of its four ligands runs through the glycosidic oxygen to the rest of the actual molecule. There is no instruction in these clauses to sever that bond or cap it with a hydrogen when ranking the ligands. Carbohydrate α/β nomenclature is a separate convention.

A controlled parser test changes the parent reached through the same prefix. In `[(2R)-oxan-2-yl]oxymethane` the ring oxygen outranks the methoxy oxygen because its attached carbon has neighbours C,H,H where the methyl has H,H,H. In `2-[[(2R)-oxan-2-yl]oxy]-2-methylpropane` the tert-butoxy oxygen wins because its attached carbon has C,C,C. OPSIN 2.10.0 gives opposite local parities at the oxane center and whole-molecule **R** in both. Naming oxane as the parent instead, as `(2R)-2-methoxyoxane` and `(2R)-2-(tert-butoxy)oxane`, gives the same two respective structures. This test shows the parser distinguishes a change in priority that occurs across the boundary of a named prefix.

## Controls from genuine saccharide records

| Public structure | Local donor configuration | Link to acceptor | Whole-molecule donor C1 |
|---|---|---|---|
| [Nigerose, CID 439512](https://pubchem.ncbi.nlm.nih.gov/compound/439512) | α-D-glucopyranosyl | 1→3 | R |
| [Isomaltose, CID 439193](https://pubchem.ncbi.nlm.nih.gov/compound/439193) | α-D-glucopyranosyl | 1→6 | S |
| [Man(α1→2)Man(α1→2)Man, CID 25194049](https://pubchem.ncbi.nlm.nih.gov/compound/25194049) | Middle α-D-mannopyranosyl | 1→2 | R |
| [Man(α1→2)Man(α1→3)Man, CID 91858407](https://pubchem.ncbi.nlm.nih.gov/compound/91858407) | Middle α-D-mannopyranosyl | 1→3 | R |

For each control the public computed name parses to the public stereochemical SMILES, including the unspecified reducing end. The disaccharides show why borrowing an R/S letter from a sugar template can fail. The two trimannose records give a closer comparison to the actual discrepancies. Their middle donor carries a mannose at its own O2 and attaches through its C1 to O2 or O3 of the next mannose. The corresponding middle-donor **and its nested terminal donor** have identical substituent text in the disputed sites except for one letter. The middle donor starts with `(2R,3S,4S,5S,6R)` in the trisaccharides and `(2S,3S,4S,5S,6R)` in the disputed names.

## A comparison that the rest of these glycans cannot reverse

At each disputed C1, the first-shell ligand priorities are O = O > C > H. Both oxygens lead to a carbon. Each of these two carbons in turn leads to C,C,H. To break the tie, inspect the two carbon branches on each side, keeping descendants grouped by parent as in [Sequence Rule 1a for saturated compounds](https://iupac.qmul.ac.uk/BlueBook/P9.html#9202010103).

| From the donor C1 | Comparison at sphere four, sorted within each group and between equal-ranked carbon branches |
|---|---|
| Through the ring O to donor C5 | (O,C,H), (O,H,H), from C4 and C6 |
| Through the glycosidic O to acceptor C2 | (O,O,H), (O,C,H), from C1 and C3 |
| Through the glycosidic O to acceptor C3 | (O,C,H), (O,C,H), from C2 and C4 |

The glycosidic oxygen outranks the ring oxygen in both motifs. The other ligands are carbon and hydrogen, in that order. In the deposited SMILES the CW tetrahedral tag normalized to the reference order (ring O, C2, glycosidic O, H) is the same at all four sites. Moving the glycosidic O to the front is a three-cycle, which preserves that parity. The resulting priority-ordered configuration is therefore **R**. This also gives a direct check independent of the software-generated CIP letter. The table uses ordinary oxygen-bearing mannose residues. Replacing an indicated oxygen with nitrogen, changing an earlier bond, or changing local stereochemistry calls for a fresh comparison. There is no dependence here on a sequence rule for stereogenic ligands, the unknown reducing-end configuration, or a distant ring closure.

Locant paths below start at the reducing end. Each number chooses the acceptor hydroxyl to follow outward to the next donor. The [11-residue record](https://pubchem.ncbi.nlm.nih.gov/compound/11400707) has this conflict at paths (4,4,3,2) and (4,4,6,3). The [13-residue](https://pubchem.ncbi.nlm.nih.gov/compound/71297330) and [14-residue](https://pubchem.ncbi.nlm.nih.gov/compound/71297337) records each show it at (4,4,6,3). All four sites have the same five local parities as the middle residue of the matching trisaccharide. Their systematic names' **2S** conflicts with their deposited stereochemical structures. The endpoint of this analysis is the public record. It does not establish which upstream software or curation step introduced the letter, and it gives no experimental reassignment.

## Replay

The [evidence packet](data/glucan-ring-motion/pubchem-prefix-scope.json) stores the public names, structures, InChIKeys and OPSIN output, plus the four synthetic oxane controls. The public source properties can be retrieved together from the [PubChem PUG REST endpoint](https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/cid/25194049,91858407,439193,439512/property/IUPACName,SMILES,InChIKey/JSON). The [site-specific edit audit](data/glucan-ring-motion/EXTERNAL.md) tests the effect of flipping the printed letters in the original long names.

```sh
python3 validation/ring-chronology/check_glucan_prefix_scope.py
# To repeat all eight name-to-structure conversions with the pinned release:
python3 validation/ring-chronology/check_glucan_prefix_scope.py --opsin-jar path/to/opsin.jar
```
