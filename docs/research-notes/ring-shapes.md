# How many shapes does one ring need?

[Research notes](README.md) · [Flexible rings (PDF)](flex-note.pdf) · [Diamond lattice (PDF)](diamond-note.pdf)

Take **1,2,4,7,8,11,12,16-octamethylcyclooctadecane**. Its ring has 18 carbon atoms. At eight of them, a methyl group and a hydrogen can exchange places. The eight choices give 256 configurations. How many can share the *same positions of all 18 ring carbons*?

![Projection of one certified structure and the counts for two backbones, showing 64 configurations on the first alone, 128 on either and 64 on its mirror alone.](../../assets/ring-shapes.svg)

**One ring shape fits at most 192. Two suffice for all 256.** The picture projects the carbons of record `11111001` from the [coordinate file](../papers/data/ring-flex/chemistry/molecules/shared.sdf). Hydrogen atoms are omitted from the drawing but included in the contact tests.

## Why the limit is 192

Number the ring from zero in the coordinate file. Read sites 0, 3, 4, 7, 8, 12, 15 and 16 in that order. Each bit records the hand in the local order previous carbon, next carbon, methyl, hydrogen. The bits are local orientation signs. Assigning R or S also requires the ligand priorities.

The short path from site 16 to site 0 goes through just one intervening carbon. On **any fixed backbone**, at least one of the four choices for this pair fails the clearance test. Each choice would account for 64 configurations of the other six sites. That leaves at most three groups of 64.

The construction attains the bound. The first shape excludes 00. Reflection reverses every local sign, so its mirror excludes 11.

| Shape | 00 | 01 | 10 | 11 | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 0 | 64 | 64 | 64 | 192 |
| Its mirror | 64 | 64 | 64 | 0 | 192 |
| Distinct configurations across both | 64 | 64 | 64 | 64 | **256** |

The two middle columns explain the overlap of 128. The file stores a single witness per configuration, using the first shape whenever possible. It therefore contains 192 records on that shape and 64 on the reflected shape.

[Geometric exclusion](../../tools/flexible_pair.py) · [Construction and integer interval checks](../../tools/flexible_eighteen.py) · [Input coordinates and methyl rotations](../papers/data/ring-flex/chemistry/eighteen.json)

## Two configurations that need the ring to twist

First require exact staggering on the diamond lattice. The enumeration finds **1,088 indexed carbon placements** on 384 backbones, giving 254 configurations under the unshared-vacancy condition. Two complementary assignments are missing. For either assignment, dropping any one of its eight signs leaves a realizable seven-site observation. Even allowing the terminal methyl groups to rotate leaves the same two exclusions at the lattice threshold.

Allow the ring torsions to vary while keeping bond lengths and angles fixed. Both missing configurations now fit. Their names use the lowest locants, starting at coordinate site 15, so the order differs from the bit strings.

| Local signs | Descriptors at locants 1, 2, 4, 7, 8, 11, 12, 16 |
| --- | --- |
| `00000110` | S, S, S, R, S, R, S, S |
| `11111001` | R, R, R, S, R, S, R, R |

[Staggered enumeration](../papers/data/diamond-transport/chemistry/logic/ring18.json) · [All 256 names and SMILES](../papers/data/ring-flex/chemistry/molecules/names.tsv) · [RDKit and OPSIN checks](../papers/data/ring-flex/reports/rdkit-2025.json)

## What the model fixes

- The bonds have ideal tetrahedral angles, with C–C lengths of 154 pm and C–H lengths of 109 pm. A backbone fixes indexed ring carbons up to translation and proper rotation. Methyl positions and rotations may vary.
- The 192 bound and construction hold with nonbonded C–C distances above 251 pm, nonbonded C–H above 216 pm and an H–H cutoff anywhere from 188.8 to 200.5 pm for hydrogens on different parents. The staggered threshold is about 188.828 pm, inside this interval.
- If each configuration may have its own backbone, all 256 also admit [separate placements](../papers/data/ring-flex/chemistry/molecules/individual.sdf) clearing 212 pm between hydrogens on different parents. Use the interval certificates for strict bounds. The SDF files round coordinates for exchange.

The model answers a static geometry question. Synthesizability, energy, populations and interconversion rates remain separate questions.

## Beyond one pair

For suitably separated pairs of substituted sites in the flexible-ring construction, each pair omits one of four choices on a fixed backbone. Each backbone therefore covers a subset of a product of three-choice sets. The construction also realizes the required products. At H–H cutoffs from 188.8 to 198 pm the minimum numbers of backbones for one through six such pairs are **2, 3, 4, 7, 10 and 15**.

[BackboneCapacity.lean](../../TetraStereo/Combinatorics/BackboneCapacity.lean) proves the reduction under the geometric hypotheses and a lower-bound recurrence. The geometric arguments are in the [note](flex-note.pdf). The [separate finite check](../../tools/flexible_boxes.py) rules out 14 backbones for six pairs. [Covering witnesses](../papers/data/ring-flex/reports/boxes.json)

## Replay

From the repository root, the first command checks the coordinate enclosures using Python’s standard library. The other commands check the geometry and counting arguments, including the staggered exclusions. Keep assertions enabled.

```sh
d=docs/papers/data
v=validation/ring-chronology
python3 tools/flexible_eighteen.py "$d/ring-flex/chemistry/eighteen.json"
python3 "$v/check_flexible_rings.py" "$d/ring-flex"
python3 tools/flexible_boxes.py
python3 "$v/check_diamond_logic.py" "$d/diamond-transport/examples"
python3 "$v/check_diamond_free.py"
```

For the molecular comparison use Python 3.12, RDKit 2025.09.6, NumPy and igraph 0.11.9. Set `OPSIN_JAR` to the [OPSIN 2.10.0 command-line JAR with dependencies](https://github.com/dan2097/opsin/releases/tag/opsin-2.10.0). The reader checks the JAR hash. Omitting the last option skips name parsing.

```sh
python3 validation/ring-chronology/check_flexible_molecules.py \
  docs/papers/data/ring-flex/chemistry/eighteen.json --opsin "$OPSIN_JAR"
```

Both coordinate collections yielded 256 distinct canonical isomeric SMILES and 2,048 matching CIP assignments each. OPSIN recovered all 256 structures from the names. This comparison tests the supplied names on this family. [Replay code](../../validation/ring-chronology/check_flexible_molecules.py) · [Full geometric results](../papers/data/ring-flex/reports/rings.json)
