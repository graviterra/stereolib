# Coordinates, chemical identities and replay conditions

`reference-7` is closed reducing-end α-maltoheptaose. Its stereochemical InChIKey and formula match the [PubChem record](https://pubchem.ncbi.nlm.nih.gov/compound/9919918) in `pubchem-9919918.json`. The twelve-residue files are constructed constitutional isomers with a specified α reducing end. The deposited 3D coordinates in all five SDFs were generated locally. PubChem supplied the seven-residue structure reference and the separate glycan controls. None of the 3D files is a crystal structure.

| SDF stem | Model or seed | R/S by full-graph assignment | InChIKey |
|---|---|---|---|
| reference-7 | α(1→4) chain, seed 2731 | 26 / 9 | BNABBHGYYMZMOA-AHIHXIOASA-N |
| linear-12, linear-12-b | α(1→4) chain, seeds 2731 and 6977 | 46 / 14 | GVLLXJWXCIPCSR-MDGCXCLMSA-N |
| branched-12, branched-12-b | Residue 9 donates to O6 of residue 4, seeds 2731 and 6977 | 44 / 16 | DBMKZNQUSMUYEF-DWTGTHOUSA-N |

The JSON metadata identify each heavy SDF atom by its zero-based residue and atom index within the starting glucose SMILES. The first six monomer atoms are C6 through C1. The JSON linkage list stores each donor's parent and the accepting carbon locant. Residue numbers in the paper are one-based. With the 12-mer residue order fixed, the two changed centres are C3 of residue 8 and C1 of residue 9.

The [generator](../../../../validation/ring-chronology/generate_glucan_conformers.py) uses RDKit 2025.09.6, ETKDGv3, random initial Cartesian coordinates, one embedding thread, up to 70 embedding iterations, explicit hydrogen atoms and MMFF94 with a 2,000-iteration cap. All five optimizations returned convergence status zero. Regeneration with the deposited seeds reproduced all five SDFs byte for byte in the original software environment. Exact geometry checks use the deposited four-decimal Cartesian coordinates in ångströms. Force-field convergence and exact geometry on rounded coordinates are different claims.

The [public structure and name audit](EXTERNAL.md) gives retrieval details and the optional pinned Java parser command. The [matched mannotriose controls](../../glucan-prefix-scope.md) explain which of the contradictory C1 letters fits each published structure. RDKit labels, PubChem structural records, explicit priority derivations and coordinate-motion certificates are recorded separately. Claude Fable 5.2 independently checked the C2-acetamido priority comparison and the hypotheses on the disjoint ring disks. The accompanying proofs and replays supply the evidence.
