# Data for the glycan systematic-name comparison

The [study](../../glycan-name-collisions/README.md) separates the name-blind screen from the chemical and parser controls. PubChem PUG REST data were retrieved on 9 December 2026. No database records were edited.

- `formula-cids.json` stores the response to [the molecular formula query](https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/fastformula/C46H78N2O36/cids/JSON?MaxRecords=1000).
- `structures.json` combines the PUG compound property rows for SMILES, InChIKey and MolecularFormula for every CID in that response. `design.md` and `predictions.json` preserve the structure-only test. The design was recorded locally and has no third-party timestamp.
- `names.json` holds the subsequently requested IUPACName fields for the same CIDs. `parsed.json` stores each eligible record's unedited OPSIN output. Paths, source/parsed letters, counts, and the four collision identifiers are in `outcomes.json`.
- `coded-probes.json.gz` stores the outputs of binary-coded R/S token inversions. With the original names and deterministic probe rule, every input can be regenerated. `repairs.json` stores zero-based character offsets, diagnostic edited names and their parser outputs.
- `independent/` contains a second set of PubChem structure and name inputs plus the GlyGen/WURCS sequence controls. `isopanose.json` is the public comparison record. The small-molecule interventions are deposited in the adjacent `glycan-branch-reuse/` directory.

The 60 discordant records are real database observations. Their rate is specific to this formula-selected and chemically restricted panel. Agreement with another database encoding provides an independent representation check, not independent experimental evidence.
