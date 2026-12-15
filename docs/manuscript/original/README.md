# Six-vertex ring motion · 9 December 2026

**[Read the original 16-page draft](manuscript.pdf)** · [Editable LaTeX and figures](manuscript-source.zip) · [Verification package](research-package.zip) · [Checksums](SHA256SUMS)

*Straight-edge motion of six-vertex graphs and the stereochemistry of ring skeletons* asks when two drawings of a labelled graph on six sites can move into one another with all edges straight. Edge lengths and angles may vary. The classification concerns mathematical embeddings. The chemistry examples carry additional assumptions.

This is the TetraStereo project draft as written on 9 December. It has not been peer reviewed. Its proposed count of 28 components differs from a published lower bound of 30. The supporting material includes an independent motion certificate for scrutiny. The later integrated manuscript expands the scope of this draft.

## What to open

- **manuscript-source.zip** contains all eleven source and figure files plus their manifest. The same eleven files occur in the verification package. Read `BUILD.md` for typesetting instructions.
- **research-package.zip** includes the same PDF, its sources, the coordinate fixtures, replay programs, version information and 18 captured outputs in `receipts/`. These cover 16 checks and two extra release-specific propellane runs.
- The complete six-site package is in `archives/six-vertex-evidence.zip`. Its replay files are also in `replay/`. Open `companion/straight-bond-evidence.zip` separately for the 48 diether models and related calculations.

## Verify without building

Download the files together. Run `sha256sum -c SHA256SUMS` here. Extract each ZIP into a separate empty folder, then run the same command from each extracted root. Read `START-HERE.md` in the research package before running any checks. No Lean build, software installation or quantum calculation is needed for file verification. The numerical studies and formal statements have different scopes.

## Preservation

The PDF and source ZIP retain the original bytes. The distributed research ZIP preserves every original file path across all three archives. It abbreviates local paths in seven compressed program logs, removes owner fields from two tar overlays, adjusts navigation and refreshes the affected manifests. The underlying source overlays and numerical results are unchanged. The historical input and software checksum lists refer to development dependencies, some outside the ZIP.

The original development ZIP had SHA-256 `a60cb4e4c0c7b06f4ee13be6a89cef62878bd9611e270301e0662918cc9f2dcd`. Use the linked manifest for the download.
