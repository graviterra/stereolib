# A branched glycan can retain its constitution and lose anomeric information in a name round trip

The [PubChem structure records](pubchem-external-controls.json) and their [computed IUPAC names](pubchem-external-names.json) provide two independent inputs to a stereochemical comparison. We reconstructed each ring from each isomeric SMILES, located its anomeric carbon, and measured the local tetrahedral parity in a consistent neighbour order. No Cartesian coordinates or isotope substitutions were needed. In the three branched glycans, the reducing GlcNAc C1 has unspecified stereochemistry in the public record. We retained that uncertainty.

| PubChem compound | Pyranose residues | Whole structure R / S / unspecified | C1 sites changed by parsing the source name in OPSIN 2.10.0 |
|---|---:|---:|---|
| [β-Cyclodextrin](https://pubchem.ncbi.nlm.nih.gov/compound/444041) | 7 | 28 / 7 / 0 | None |
| [GlyTouCan G56202TA](https://pubchem.ncbi.nlm.nih.gov/compound/11400707) | 11 | 23 / 31 / 1 | Two, on paths (4,4,3,2) and (4,4,6,3) |
| [Glc2Man9GlcNAc2](https://pubchem.ncbi.nlm.nih.gov/compound/71297330) | 13 | 31 / 33 / 1 | One, on path (4,4,6,3) |
| [Glc3Man9GlcNAc2](https://pubchem.ncbi.nlm.nih.gov/compound/71297337) | 14 | 34 / 35 / 1 | One, on path (4,4,6,3) |

A path starts at the reducing residue. Each number identifies the parent hydroxyl bearing the next residue toward the branch tip. For example, (4,4,6,3) traverses four glycosidic bonds. Each branched record has two branching residues and two N-acetylglucosamines. Their complete acceptor locants and tetrahedral parities were read directly from each deposited SMILES and checked again after atom renumbering. Applying the local rule to both hypothetical completions of the one missing anomer reproduced all 187 defined letters in these three records; only the withheld C1 depends on the completion. β-Cyclodextrin provides a separate cyclic control. Its seven α(1→4)-linked residues all give R,R,R,S,R, and its public systematic name contains exactly 28 R and seven S descriptors.

## What actually changes

[OPSIN](https://doi.org/10.1021/ci100384d) 2.10.0 returned the same β-cyclodextrin stereograph as the database. In the three branched records, the parser retained the complete constitution but changed the indicated C1 centres from R to S. Direct comparison of the local tetrahedral tags in a common cyclic neighbour order also detected these inversions. Every other centre retained its configuration. The free reducing end remained unspecified on both sides.

We tested every one of the 187 one-letter R/S inversions in the three source names. The following edits to the unmodified ASCII names, counted from offset zero, recovered the full source isomeric SMILES after canonicalization and the full Standard InChI:

| CID | Characters changed from S to R in the local `2S` token |
|---|---|
| 11400707 | 94 and 293 together. Each edit alone restores exactly one of the two discrepant centres. No single inversion suffices. |
| 71297330 | 423 |
| 71297337 | 488 |

This is a reproducible difference between a computed database name, one parser, and the stereochemical graph in the same database record. Editing a descriptor is a diagnostic control. It neither proposes a preferred IUPAC name nor establishes which processing stage introduced the disagreement. The published name and SMILES inputs remain unaltered in the deposit. These are stereochemical graph records and do not establish measured conformations or solution populations.

## Replay

The [checker](../../../../validation/ring-chronology/check_glucan_external_records.py) replays the stored OPSIN outputs for the unmodified names, the selected edits, and all single inversions. To regenerate every name parse, append `--opsin-jar /path/to/opsin-cli-2.10.0-jar-with-dependencies.jar` to the command below. The checker validates the jar hash and submits all names in one Java process. The compound-properties and systematic-name responses were retrieved on 9 December 2026 through the PubChem PUG REST API.

```sh
python validation/ring-chronology/check_glucan_external_records.py
```

A [held-out monoglucosyl member](MONOGLUCOSYL.md) subsequently reproduced the predicted single discrepancy.
