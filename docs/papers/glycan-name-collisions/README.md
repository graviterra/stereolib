# Four pairs of distinct glycans share computed systematic names

[Independent structure-file and sequence witnesses](../data/glycan-fragment-transfer/independent/README.md) · [All 60 source-guided repairs](../data/glycan-fragment-transfer/repairs.json)

PubChem [CID 91859405](https://pubchem.ncbi.nlm.nih.gov/compound/91859405) and [CID 91858366](https://pubchem.ncbi.nlm.nih.gov/compound/91858366) have different terminal mannose anomers. All 457 characters of their computed systematic names agree. The structural difference is present in the PubChem connection tables and in the corresponding [α](https://glygen.org/glycan/G34059IB) and [β](https://glygen.org/glycan/G92303LR) carbohydrate sequences. No parser is needed to verify that one name cannot identify both structures.

![Two seven-residue glycans with one literal PubChem systematic name](figure.png)

| Distinct PubChem records | Where the local parity differs, from the reducing end | What OPSIN 2.10.0 reads |
|---|---|---|
| 91859405 and 91858366 | C1 on the 4,4,6,3 path | 91859405 |
| 91848153 and 91862872 | C1 on the 4,4,3,6 path | 91862872 |
| 91854055 and 91858938 | C1 on the 4,4,3 path | Neither source |
| 101591430 and 156619132 | C1 on the 4,4,6,3 path | Neither source |

Each path gives the successive acceptor locants of a walk out through the residue branches. In the last two rows the third stereograph is the parser output. We did not establish the name assigned to that third stereograph by any database.

## What predicted the disagreements

We selected 129 eligible seven-residue structures from 149 returned formula matches. All 129 structures have distinct stereochemical InChIKeys, and together they have 125 distinct computed names. Identical outward branches can have the same local hand and require different whole-molecule R/S letters because the parent presents different ligands at the attachment. Before retrieving the panel names, we identified 66 records with repeated branches requiring different donor C1 letters. All 60 failing round trips fell in this group. Six warned records were correct and all 63 unflagged records were correct. The stronger directional prediction correctly localized 69 of 74 changed sites and overcalled eleven. It missed five. The [design](../data/glycan-fragment-transfer/design.md), [structure-only predictions](../data/glycan-fragment-transfer/predictions.json) and [observed outcomes](../data/glycan-fragment-transfer/outcomes.json) are separate.

The [36-congener study and open-chain isopanose intervention](../data/glycan-branch-reuse/README.md) illustrate how an absolute descriptor can be copied across inequivalent attachments. The [eight human milk oligosaccharides](../data/glycan-public-panel/README.md) provide successful controls. In isopanose, repeating one descriptor in a single multiplied substituent cannot express the required O4-R, O6-S combination. The paper distinguishes this printed evidence from an inference about the internal algorithm of a name generator. We did not measure a database-wide error rate.

## What a generator can do

Within the stated family of neutral O-linked aldohexopyranoses with optional C2 acetamido groups, a specified donor subtree needs one bit of information from its external attachment. It determines which of the two oxygens ranks higher at root C1. The root's remaining positions and the entire descendant subtree retain their letters on reattachment. Computing the labels in context before sharing text prevents this specific error. The receiving residue can change its own descriptors.

For an n-residue tree with a fixed m-residue outward fragment, the worst possible number of incorrect copies under the *better* of the two constant donor-C1 letters is exactly ⌊n/(2m+1)⌋ in ordinary hosts and ⌊(4n+1)/(8m+3)⌋ when C2-acetamido hosts are allowed. The proof (unpublished) gives explicit attaining trees. This limit is for one fixed fragment type under a context-free assignment, not for chemical nomenclature generally.

Given the reference structure, changing each implicated character and reparsing corrected all 60 discordant panel names. The diagnostic names are not proposed preferred IUPAC names. A reader with only the duplicated string cannot determine the intended structure.

## Replay

Use Python 3.11 and RDKit 2025.09.6 with assertions enabled. Run from the repository or extracted archive root.

```sh
python validation/ring-chronology/check_glycan_name_collisions.py
python validation/ring-chronology/check_glycan_fragment_transfer.py
python validation/ring-chronology/check_glycan_name_repairs.py
python validation/ring-chronology/check_glycan_context_lower_bound.py
python validation/ring-chronology/check_glycan_branch_reuse.py
python validation/ring-chronology/check_glycan_public_panel.py
```

The stored parses are sufficient for offline replay. To regenerate them, pass `--opsin-jar /path/to/opsin.jar` to the relevant replay. The name-repair replay checks all 773 group interventions and the final edited names against the specified jar. Java and a jar with SHA-256 `300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45` are needed only for live parsing. Build the editable note with `tectonic name-collisions.tex` in this directory. The mathematical results are paper proofs with Python checks. No Lean build was performed.
