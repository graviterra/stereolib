# Eight human milk oligosaccharide names reproduce their PubChem structures

OPSIN 2.10.0 parsed all eight preselected PubChem systematic names and reproduced every stored structure, including 144 assigned tetrahedral sites and two unspecified sites. These eight records are outside the Glc(k)Man9GlcNAc2 series where we found discrepant donor assignments.

| Name used for the PubChem query | PubChem CID | Rings in deposited structure | Assigned | Unspecified |
|---|---:|---:|---:|---:|
| 2′-Fucosyllactose | [170484](https://pubchem.ncbi.nlm.nih.gov/compound/170484) | 2 | 14 | 0 |
| 3-Fucosyllactose | [16216990](https://pubchem.ncbi.nlm.nih.gov/compound/16216990) | 3 | 14 | 1 |
| 3′-Sialyllactose | [123914](https://pubchem.ncbi.nlm.nih.gov/compound/123914) | 2 | 15 | 0 |
| 6′-Sialyllactose | [643987](https://pubchem.ncbi.nlm.nih.gov/compound/643987) | 2 | 15 | 0 |
| Lacto-N-tetraose | [440993](https://pubchem.ncbi.nlm.nih.gov/compound/440993) | 4 | 19 | 1 |
| Lacto-N-neotetraose | [121853](https://pubchem.ncbi.nlm.nih.gov/compound/121853) | 3 | 19 | 0 |
| Lacto-N-fucopentaose I | [16219579](https://pubchem.ncbi.nlm.nih.gov/compound/16219579) | 4 | 24 | 0 |
| Lacto-N-fucopentaose II | [168012](https://pubchem.ncbi.nlm.nih.gov/compound/168012) | 4 | 24 | 0 |

We froze the [eight query strings and inclusion rule](selection.txt) locally before inspecting these records or parsing their systematic names. There is no independent timestamp. Each [exact name query](manifest.json) returned one CID. Numbered JSON files 1–8 preserve the respective PubChem PUG REST property responses. We passed the eight unedited [IUPACName values](names.txt) to OPSIN and preserved [all outputs in query order](opsin-2.10.0.smi).

The [replay](../../../../validation/ring-chronology/check_glycan_public_panel.py) finds a unique constitutional correspondence in each pair. Along it, the replay compares assigned versus unspecified sites and the orientation at every assigned site, compensating for atom order. It independently checks canonical isomeric SMILES and full Standard InChI equality. Artificial single-site inversion and removal controls exercise both discrepancy categories. Run with an RDKit-enabled Python and add `--opsin-jar PATH` to regenerate the eight outputs with the hash-checked OPSIN 2.10.0 jar.

There were zero parser failures, constitutional changes, changes between assigned and unspecified sites, or inversions. The public records include open-chain and cyclic depictions of the reducing end. We compared each form as deposited. The panel supplies controls for these eight records; its size and deliberate selection do not support a database-wide error rate.
