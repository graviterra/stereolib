# What ring descriptors can recover

The answer depends on which atoms are read. A 16-carbon ring can give identical uppercase descriptors across an arbitrarily large set of diastereomers. In a tree of ordinary aldohexopyranoses, reading all five stereocentres of each residue recovers every indexed hand. The latter result requires at most four bonds of constitutional information around each carbon, regardless of the tree's size or branching.

## Why four bonds suffice for the sugar trees

Use finite trees of closed, unmodified, saturated aldohexopyranose units with ordinary isotope composition. Each non-root residue donates C1 through O to C2, C3, C4 or C6 of a different parent. Each acceptor hydroxyl is used at most once. The reducing end remains cyclic. Fix connectivity and atom correspondence, and allow either tetrahedral hand at each C1 through C5. This includes epimers and both anomers. A claim about all $2^{5n}$ indexed hand words does not count isolable compounds or quotient by graph symmetry.

Rank the four branches by [CIP Sequence Rule 1a](https://iupac.qmul.ac.uk/BlueBook/P9.html#920201). Starting one bond from the focus, compare atomic-number rows in order of increasing distance, keeping children of a higher-ranked parent ahead of those of a lower-ranked parent. Tied siblings can be ordered by the following spheres. Resolving a tie at greater depth cannot change an earlier unequal row. In this fixed-valence domain, the preceding parent labels specify how many children belong to each block. The [local reader](../../../tools/local_ring_priority.py) stops with a certificate as soon as all four branches have different keys. It abstains if any explored path revisits an atom before certification or its search limit is reached. An abstention does not assert a missing molecular descriptor.

For a focus in one sugar, retain that residue and all residues directly linked to it. Cap any links from those neighbours to still more distant residues with OH, matching the surviving oxygen by its bond to the retained carbon. A path from the focus into an adjacent unit uses at least two bonds to reach its attachment carbon. Another link on that unit must use a different carbon. Reaching that carbon takes at least one more bond, and reaching its linkage oxygen takes another. The first possible oxygen-neighbour change from C to H is therefore at distance **five** or greater. No nonbacktracking path of length four repeats an atom. All links between residues are bridges, and the only cycles are the six-membered sugar rings.

There are five possibilities for the focal residue's donor, including its being free. Each of its four acceptor sites can be occupied or free. The 80 resulting local structures exhaust the possible first four spheres at the five tagged carbons. Their enumeration gives the following first strict comparisons. The counts describe the enumeration, with no weighting by chemical abundance.

| First strict order at distance | Focal carbons among the 400 comparisons |
|---|---:|
| 2 bonds | 176 |
| 3 bonds | 176 |
| 4 bonds | 48 |

The largest required distances for **C1 through C5 are 4, 2, 3, 3 and 2**, respectively. The ligand orders depend solely on constitution. Consequently an ordinary R/S letter inverts the known permutation from ligand priority to the chosen atom frame and gives that carbon's hand independently of every other hand. With the atom correspondence given, the complete molecular array is invertible on all $5n$ positions.

**Why three bonds can fail.** Take just two pyranoses linked C1–O–C4. At the donor C1 the ring oxygen and glycosidic oxygen give the same first three rows: (8), (6), (6,6,1). At the fourth row the ring oxygen gives (8,6,1 | 8,1,1) and the glycosidic oxygen gives (8,6,1 | 8,6,1). The bars show the contributing carbon parents. The glycosidic oxygen wins. This ordinary disaccharide already attains the worst-case distance.

The [earlier residue-specific calculator](../../../tools/glucopyranose_tree_cip.py) supplies R/S for the supported linkages and additional modifications. The present calculation uses an atom graph without recognizing residues. Residue structure is used in the proof that four bonds always suffice in this particular family. No extension to acetamido, isotopically modified, open-chain or arbitrarily cross-linked glycans is asserted.

## Large and chemically distinct controls

The replay constructs a 127-residue linear 1→4 chain and a 127-residue full binary tree with 1→4 and 1→6 edges. At their 635 tagged carbons the counts at distances 2, 3 and 4 were (255, 254, 126) and (255, 317, 63), respectively. After inversions at 317 and 326 indexed positions, respectively, fresh intact-molecule RDKit labels changed exactly at the inverted positions. The all-size proof uses the 80 local structures.

The same atom-graph calculation also covered every tagged carbon in the following structures, including examples outside the sugar-tree theorem. Each row used the deposited PubChem SMILES, atom renumbering, and individual site inversions. Only the structure was taken from PubChem. The distance and comparison with RDKit are our calculations.

| Compound | PubChem record | Tagged positions | Farthest strict comparison |
|---|---|---:|---:|
| (−)-Borneol | [1201518](https://pubchem.ncbi.nlm.nih.gov/compound/1201518) | 3 | 3 |
| Cholestanol | [6665](https://pubchem.ncbi.nlm.nih.gov/compound/6665) | 9 | 5 |
| Sucrose | [5988](https://pubchem.ncbi.nlm.nih.gov/compound/5988) | 9 | 3 |
| Raffinose | [439242](https://pubchem.ncbi.nlm.nih.gov/compound/439242) | 14 | 3 |
| Stachyose | [439531](https://pubchem.ncbi.nlm.nih.gov/compound/439531) | 19 | 3 |

The [archived structure fields](pubchem.json) were retrieved by compound name from the PubChem PUG REST property service on 9 December 2026. RDKit 2025.09.6 supplied whole-molecule comparison labels. These checks concern specified graphs and local tetrahedral configuration only.

## How the negative and positive results fit together

* The [16-site construction](../stereogenic-pendant-ring-inverse.md) has $2^{16b}$ pairwise diastereomers at each fixed side-chain length parameter $b$. Their ring-only arrays coincide and their pendant letters distinguish them. The eight-site control separates enantiomeric pairs from diastereomers.
* The [one- or two-root proof](../two-root-ring-recovery.md) permits independent stereogenic side chains on specified saturated monocycles. At each tagged ring carbon the two off-cycle trees must differ constitutionally. At each tagged pendant carbon the three outward trees must be pairwise different. A tied tagged root needs another carbon on the cycle. Path-addressed auxiliary letters and their constitutional rankings recover every indexed hand. These observations add information beyond a molecule's reported final ring letters.
* The [polycycle examples](../multiple-cycle-occurrences.md) separate reachability from strict ranking. In borneol, two paths to the same bridgehead give the same recoverable hand. In the spiro example, changing an inaccessible hand leaves the observed arm unchanged. In decalin, whether an arm supplies a strictly ranked donor depends on which bond is followed.

Marshall and Lewellyn's [1977 betweenanene paper, especially footnote 8](https://doi.org/10.1021/ja00452a057), reported experimental distinctness in an equal-bridge alkene where the conventional end priorities tie. Their experiment and the present constitutional and descriptor calculations ask related questions about what a label distinguishes. They did not report the pendant family or the sugar-tree bound, and our calculations do not establish isolation of any of the formal configurations. No claim of historical priority, normative adoption or universal nomenclature completeness is made.

## Replay

Use Python 3.11 with RDKit 2025.09.6 and assertions enabled. Run from the repository root or extracted reproduction archive.

```sh
python validation/ring-chronology/check_pendant_ring_blindness.py
python validation/ring-chronology/check_rooted_occurrence_certificate.py
python validation/ring-chronology/check_multiple_cycle_occurrences.py
python validation/ring-chronology/check_local_ring_priority.py
```

The last script generates the 80 environments and the two 127-residue graphs. It uses the molecular constructor from the earlier sugar replay, and checks the new reader against independently assigned molecular labels. The polycycle replay separately builds the opened digraph as an acyclic RDKit structure before checking its occurrence letters. None of these results has been formalized in Lean or externally reviewed as an IUPAC rule.
