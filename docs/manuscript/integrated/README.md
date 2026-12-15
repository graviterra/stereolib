# Straight-edge motion of six-vertex graphs and the stereochemistry of ring skeletons

**Integrated working draft · 14 December 2026 · 1,119 pages.** This is a TetraStereo project manuscript under scientific review. Its opening question is whether two drawings of the same graph can be joined by a continuous motion while every edge stays straight and forbidden contacts are avoided. Later sections study how stereochemical constraints change the problem.

[Read the draft](manuscript.pdf) · [Editable source and figures](manuscript-source.zip) · [Full cage verification package](cage-proofs.zip) · [Checksums](SHA256SUMS)

## What each file covers

| File | Contents |
| --- | --- |
| [manuscript.pdf](manuscript.pdf) | The integrated draft as typeset on 14 December, Pacific time. Subsequent standalone studies have their own evidence. |
| [manuscript-source.zip](manuscript-source.zip) | The original 838 TeX files and six figures. The main file is `docs/papers/ring-motion-manuscript/manuscript.tex`. The archive also contains source files for standalone notes. |
| [cage-proofs.zip](cage-proofs.zip) | The same manuscript, editable sources and figures, plus a 15-page cage note, interactive example, 25 JSON examples, carbon frameworks, three reports, replay tools, 99 project Lean modules, proof plans and logs. The verification work in this ZIP concerns **§§8.547–8.561**. |

The archive records 38 kernel-authority assertions in the cage proof entry file. Eight executable regression guards run separately. The recorded Lean runs include warnings about local changes in cached dependencies. The general six-vertex classification, later arithmetic and chemical discussions draw on separate arguments and data. The existence of an embedding in an ideal model does not establish experimental stability or universal IUPAC completeness.

## Check the files

Run `sha256sum --quiet -c SHA256SUMS` from this directory. Extract each ZIP into its own directory and repeat that command inside each one. The ZIP manifests cover 844 and 1,009 files respectively. To edit the manuscript, keep all source files and figures in place and open the main TeX file with Tectonic or XeLaTeX.

From the extracted cage verification package, open `turns.html` locally or run the following with Python 3.11 or newer and assertions enabled.

```sh
sha256sum --quiet -c checks/lean-sources.sha256
mkdir -p tmp/replay
python3 -B validation/ring-chronology/check_hexagon_cages.py --examples tmp/replay/examples > tmp/replay/cages.json
python3 -B validation/ring-chronology/check_hexagon_turns.py > tmp/replay/turns.json
cmp reports/cages.json tmp/replay/cages.json
cmp reports/turns.json tmp/replay/turns.json
diff -ru examples tmp/replay/examples
```

The third report uses [Suzuki et al.’s crystal data for acid 9](https://doi.org/10.1021/jo5003455.s002). See the archive README for the acquisition and replay commands. The crystal file remains external. The release check reproduced the three reports and 25 example files byte for byte, using a local copy of the crystal file with the pinned hash. The release check also verified the source dependencies and manifests. It did not compile TeX or run Lean. For a separate Lean replay, use the focused plan inspection commands in the archive README and enforce an aggregate memory limit around the entire build process tree. Avoid an umbrella build.

## Provenance

The PDF and source ZIP are unchanged. The verification ZIP preserves all science, inputs, results and build warnings. It replaces the machine-specific checkout prefix in `checks/Results.log` and `checks/Replay.log`, marks six external checkout paths as text in `docs/BUILDING.md` and refreshes the archive manifest. The table records the pre-distribution hashes. Use the linked [distribution checksums](SHA256SUMS) for the files provided here.

| Original file | SHA-256 |
| --- | --- |
| manuscript.pdf | `722fa2e233deb7cdc89cbef6fbefeef9a140e2527a1ff7316fb49f046f5d2214` |
| manuscript-source.zip | `acb420a59b857de2ca6b1e17b94307ee1473ba993b69ea770ac6ecb1e47bc95d` |
| cage-proofs.zip | `c76d28c5d61e614210e3e3cb9ed4f317d31c588fa05d9807361e5c152fd7a73a` |
