# Synthetic ring and monoalkene replay inputs

These JSONL files preserve generated molecular graphs, integer Cartesian coordinates,
atom IDs, bond order and requested sites. They contain no external source corpus.
`reference.tsv` files hold independent Jmol original/mirror readings. A dash means
completed absence; lowercase e/z encode seqTrans/seqCis. Public undetermined results
use a question mark. Reference agreement is a differential test, not a source approval.

Run commands below from the repository root. Python 3.10+ is required. Optional
RDKit 2025.09.6 is required by `random_ring_rdkit.py`, the constitutional generator,
and `random_ring_screen.py prepare`. Saved-file Jmol reference and comparison
commands do not need RDKit. Jmol binary/source jars use the SHA-256 checks and
JMOL_JAR/JMOL_SOURCES overrides in `check_figure14_regeneration.py`; no Hanson SDF
is needed. Do not overwrite the stored inputs or reference tables.

```sh
python3 validation/ring-chronology/random_ring_screen.py reference \
  validation/ring-chronology/random-rings/axis-priorities/cases.jsonl output/axis-jmol
cmp output/axis-jmol/reference.tsv validation/ring-chronology/random-rings/axis-priorities/reference.tsv
python3 validation/ring-chronology/random_ring_rdkit.py \
  validation/ring-chronology/random-rings/axis-priorities/cases.jsonl > output/axis-rdkit.tsv
```

`RandomRingReplay.lean` accepts a saved JSONL path and prints atom and bond results.
Run it only after its imports have been built, inside the enforced aggregate memory
scope described in [BUILDING.md](../../../BUILDING.md). Compare its output with the
corresponding reference table. `axis-priorities/controls.jsonl` instead uses
`controls.expected.tsv` to test public domain and geometry limits; these are public
endpoint expectations, not chemical reference labels. They include out-of-scope
hydroxy/diene inputs and are not accepted by the hydrocarbon monoalkene Jmol
`reference` command. Axis fixtures lack generator metadata; `cmp` checks exact reports as shown above.
The `compare` command also accepts these files and reports observed cohort names;
when metadata exists, it verifies the stored case hash.

`enumerate_constitutional_axes.py NEW_JSONL --carbons 8` generates connected carbon
skeletons with ethylidene attachments. It writes a new file and prints counts.
`ConstitutionalAxisScreen.lean NEW_JSONL` checks the saved constitutional comparisons
inside the same bounded Lean scope. Stored counts are in
`axis-priorities/constitutional-counts.tsv`. The constitutional sweep is finite and
covers no stereochemical completeness claim.

The other subdirectories retain smaller generated regression inputs and their
reference readings. Metadata records seeds, generator options and RDKit versions;
SMILES lists preserve selected structures. Historical before/after reports, scratch
logs and review narratives are omitted from this source package.
