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

## Endocyclic and polyene replays

The new panels preserve exact generated graphs and rounded coordinates:
`endocyclic/` (55 monoalkenes and ten scope controls), `endocyclic-closure/`
(56 records, including deliberate re-encodings), and
`cyclic-alkene-configuration/` (published molecular transcriptions, substitutions,
and 32 generated polyene holdouts). Their linked READMEs state the distinct
endpoint policies and unresolved source interpretation. Convention-dependent
configuration results do not establish unconditional IUPAC coverage.

After building the required imports with the bounded helper, run the following
commands **inside an already verified aggregate memory scope** as specified in
[BUILDING.md](../../../BUILDING.md). These commands execute validation drivers;
they are not instructions to start an umbrella build. Use fresh output names.

```sh
mkdir -p output
lake env lean --run validation/ring-chronology/RandomRingReplay.lean --endocyclic \
  validation/ring-chronology/random-rings/endocyclic/cases.jsonl > output/endocyclic.tsv
cmp output/endocyclic.tsv validation/ring-chronology/random-rings/endocyclic/reference.tsv
lake env lean --run validation/ring-chronology/RandomRingReplay.lean --endocyclic \
  validation/ring-chronology/random-rings/endocyclic/controls.jsonl > output/endocyclic-controls.tsv
cmp output/endocyclic-controls.tsv validation/ring-chronology/random-rings/endocyclic/controls.expected.tsv
lake env lean --run validation/ring-chronology/RandomRingReplay.lean --endocyclic-closure \
  validation/ring-chronology/random-rings/endocyclic-closure/cases.jsonl > output/closure-diagnostic.tsv
cmp output/closure-diagnostic.tsv validation/ring-chronology/random-rings/endocyclic-closure/expected.tsv
lake env lean --run validation/ring-chronology/RandomRingReplay.lean --endocyclic \
  validation/ring-chronology/random-rings/endocyclic-closure/cases.jsonl > output/closure-ordinary.tsv
lake env lean --run validation/ring-chronology/RandomRingReplay.lean --ring-configuration \
  validation/ring-chronology/random-rings/cyclic-alkene-configuration/cases.jsonl > output/configuration-cases.tsv
cmp output/configuration-cases.tsv validation/ring-chronology/random-rings/cyclic-alkene-configuration/cases.expected.tsv
lake env lean --run validation/ring-chronology/RandomRingReplay.lean --ring-configuration \
  validation/ring-chronology/random-rings/cyclic-alkene-configuration/holdouts.jsonl > output/configuration-holdouts.tsv
cmp output/configuration-holdouts.tsv validation/ring-chronology/random-rings/cyclic-alkene-configuration/holdouts.expected.tsv
lake env lean --run validation/ring-chronology/RandomRingReplay.lean --ring-configuration \
  validation/ring-chronology/random-rings/endocyclic-closure/cases.jsonl > output/configuration-closure.tsv
```

Independent scripts require RDKit **2025.09.6**, Python 3.10+ and Java. OPSIN is
external; download its [2.10.0 CLI release](https://github.com/dan2097/opsin/releases/tag/opsin-2.10.0).
The published release SHA-256 matches the checkers. The Hanson–Mayfield suite
is also external: its upstream repository supplies no explicit data licence,
so this package does not redistribute `compounds.smi` or `compounds_3d.sdf`.
The following downloads and hash checks prepare the source-case replay:

```sh
mkdir -p .cache
curl -fL https://github.com/dan2097/opsin/releases/download/opsin-2.10.0/opsin-cli-2.10.0-jar-with-dependencies.jar \
  -o .cache/opsin-cli-2.10.0.jar
printf '%s  %s\n' 300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45 .cache/opsin-cli-2.10.0.jar | sha256sum -c -
curl -fL https://raw.githubusercontent.com/CIPValidationSuite/ValidationSuite/6b9f9db46dadc6749da8234b05164e1e0fb413b9/compounds.smi \
  -o .cache/compounds.smi
printf '%s  %s\n' df178635c00b6c41fad820d2609fc4ff18403c63dec4e5c3e1756a6db5858059 .cache/compounds.smi | sha256sum -c -
python3 validation/ring-chronology/check_alkene_source_cases.py \
  --opsin-jar .cache/opsin-cli-2.10.0.jar --suite .cache/compounds.smi
python3 validation/ring-chronology/check_cyclic_alkene.py \
  --opsin-jar .cache/opsin-cli-2.10.0.jar --lean-cases output/configuration-cases.tsv \
  --lean-holdouts output/configuration-holdouts.tsv --lean-closure output/configuration-closure.tsv
python3 validation/ring-chronology/check_endocyclic_closure.py \
  --lean-replay output/closure-diagnostic.tsv --ordinary-replay output/closure-ordinary.tsv
```

The last checker also needs the hash-pinned Jmol binary and source jars documented
in [ring-evaluator.md](../../../docs/ring-evaluator.md); `JMOL_JAR` and
`JMOL_SOURCES` override their cache locations. It requires no Hanson corpus.
The polyene checker reads its saved fixtures directly; the monoalkene Jmol
`reference` subcommand intentionally rejects multiple double bonds and remains
restricted to explicit C/H inputs.

The small `pubchem-140927347.json` is a selected factual-field extract, attributed
to [PubChem CID 140927347](https://pubchem.ncbi.nlm.nih.gov/compound/140927347)
and its recorded naming software. It preserves the exact name, structure and
identifier used for the round-trip test, not a complete database record.
`--pubchem-json PATH` also accepts a freshly obtained full PUG-View JSON record.
No OPSIN or Jmol source/binaries, source-document images, private checkpoints or
review logs are included. The OPSIN implementation is available under its
[upstream MIT licence](https://github.com/dan2097/opsin/blob/opsin-2.10.0/LICENSE.txt).
The recorded program disagreement and molecular transcriptions retain their
explicit convention and source-review limits.

## Endpoint-rooted cross-checks

The `--ring-configuration` driver now also checks that the endpoint-rooted
public reading equals the independent-end diagnostic for every emitted CIP
assignment. Its existing reflection, axis-reversal, detached-fragment and
fixture-output checks remain active. Expected TSV files are unchanged.

`EndpointRootedAlkylSeries.lean` constructs 252 explicit-H molecules: ring sizes
3–16 crossed with straight alkyl lengths 1–18. It checks the production Rule 1a
keys tie before sphere `min(ring size, alkyl length + 1)` and favor the ring
at that sphere. Inside the verified memory scope described above, run:

```sh
lake env lean --run validation/ring-chronology/EndpointRootedAlkylSeries.lean
```

Expected stdout is `252 molecular comparisons verified`. The expanded
`EndocyclicClosure.lean` witnesses check the decisive eighth sphere of the
octyl example, duplicate origins and retention, saturated controls, carbon-cap
transfer, and the endpoint-rooted octyl/decyl readings. These are kernel
checks, not external source approval. See the
[source analysis](cyclic-alkene-configuration/source-adjudication.md).

## Alkene auxiliaries and cumulene controls

The [new panel guide](alkene-auxiliaries/README.md) describes occurrence-relative
Rule 3 observations, nested dependencies, tetrahedral donor controls and cumulene
interior-copy tests. Saved input tables are synthetic Cartesian fixtures, not
external source corpora. Their configuration readings do not establish molecular
stability or resolve the stated source-policy gaps.

With RDKit 2025.09.6 active, the pinned Jmol inputs above and Java available,
run from the public repository root:

```sh
python3 validation/ring-chronology/check_alkene_auxiliaries.py
python3 validation/ring-chronology/check_alkene_donors.py
python3 validation/ring-chronology/check_core_copies.py
python3 validation/ring-chronology/check_cumulene_interior.py /path/to/centres-1.0.jar
```

All four honor `JMOL_JAR` and `JMOL_SOURCES` and require no Hanson SDF. The last
checker uses Java source-file launching for the included adapter; this workflow
was checked with OpenJDK 25. Obtain the external binary from the
[Centres 1.0 upstream release](https://github.com/SiMolecule/centres/releases).
The checker requires SHA-256
`99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd`;
it does not substitute the separately prepared pinned-core snapshot jar.
No external JAR is redistributed here.

Recorded reference replay results:

- Auxiliary panel: Jmol 12/12 bluebook, 12/12 joined, 72/72 fused, 16/16 nested,
  and 42/42 nested-bridge readings. RDKit matches 0/12, 0/12, 72/72, 12/16,
  and 40/42 respectively.
- Donor panel: 168 coordinate tables, 336 Jmol readings, 236/336 RDKit agreement.
- Cumulene panel: 52 regenerated coordinate tables and 104 original/mirror
  Jmol readings.
- Interior trienes: eight regenerated structures, 16 Jmol readings and 32
  Centres readings across both endpoint orders.

These scripts fail when a frozen observation or regenerated table changes;
program disagreements are retained explicitly. The new Lean validation files
are `AlkeneAuxiliary`, `AlkeneAuxiliarySeries`, `AlkeneDonors`,
`AlkeneLocalityConflict`, `CoreCopies`, `CumuleneInterior`, and
`NestedAlkeneAuxiliary`. Run their kernel checks/replays only inside the verified
aggregate memory scope after building the required imports with the bounded
helper. `AlkeneAuxiliarySeries` prints
`384 bond readings on 24 graphs across both numberings`.
The endpoint-rooted alkyl series also checks the production before-return
comparison at the predicted preceding and deciding depths; its 252-case
stdout remains unchanged.

## Higher-order interior-copy interactions

`CumuleneInteriorInteractions.lean` replays every physical interior-bond subset
on nine saved graphs, their coordinate hands, and selected dependency controls.
`CumuleneRingFamily.lean` checks the raw public donor sorter, first unequal
sphere and descriptor at each tested mask. Its defaults exhaust orders 1, 2
and 8, then test boundary choices at orders 9 and 12. Passing positive integers
selects those orders with the boundary choices. `CumuleneRingTrees.lean` compares
both raw occurrence builders against all eight complete donor rays, including
branching: all masks at orders 0–8 and selected masks at 9 and 15. Run Lean
only within the verified memory scope after bounded dependency builds.

The two exposed independent replays use RDKit 2025.09.6 and the same pinned
Centres 1.0 executable JAR described above:

```sh
python3 validation/ring-chronology/check_cumulene_interactions.py /path/to/centres-1.0.jar
python3 validation/ring-chronology/check_cumulene_ring_family.py /path/to/centres-1.0.jar
```

The first verifies the SHA-pinned nine-graph input table, regenerates its graphs
and coordinates and checks 12 planar baseline readings. Axial graphs are still
regenerated but are not assigned by that planar adapter. It rejects unexpected
stderr, duplicate rows and incomplete results.

The second checks 12 primary planar readings at orders 1, 9 and 15 with empty
diagnostics, then 12 axial primary readings at orders 2, 8 and 12 with exactly
24 recorded `Stereo Focus mismatch!` auxiliary diagnostics. These diagnostics
are part of the observed primary/auxiliary distinction, not a clean auxiliary
assignment. The checker separately matches every primary label and diagnostic
line; it rejects anything else. Its JVM integer cache covers every adapter ID,
its run has a finite timeout, and optional JVM performance-data files are
disabled to avoid host lock warnings. No diagnostic text is filtered out.

The [panel guide](alkene-auxiliaries/README.md) explains the all-order molecular
proofs and convention boundaries. No new external source corpus is needed.

## Public donor parity and end ranks

The [panel guide](alkene-auxiliaries/README.md) now links the all-order donor
parity, arm-occurrence and public endpoint theorems.
`CumuleneRingEndCertificates.lean` supplies the kernel-reduced order-zero base.
`CumuleneRingEndRank.lean` exercises 50 masks at orders 0, 1, 2, 3, 4, 7 and 8,
checking the actual donor-neighbour sets, both frame parities, opposite ring
winners and public descriptors. It separately checks the mask-independent
arm premise at orders 5, 6, 9, 10, 12, 16, 20, 24 and 32.

After bounded import builds, kernel-check the certificate file and run the
end-rank driver only inside the verified aggregate memory scope described in
[BUILDING.md](../../../BUILDING.md). No external input or new reference-program
resource is required. Existing saved tables and Python checker expectations
are unchanged. The public-family statements retain their supplied-geometry,
mask-admissibility and explicit source-convention boundaries.
