# Straight-edge motion of six-vertex graphs and the stereochemistry of ring skeletons

**Can two drawings of a cage be mirror images that cannot move into each other, even when every ring is unknotted?** Start with the six-site cage in the short draft. The paper asks which measurements of the whole drawing decide whether a continuous motion exists. Every edge stays straight. Its length and angle can change. Edges cannot pass through one another.

[**Read the 16-page paper**](original/manuscript.pdf) · [**Read the integrated draft**](integrated/manuscript.pdf) · [Verification packages](#verification-packages) · [File checksums](SHA256SUMS)

These are **unsubmitted TetraStereo project drafts**. The results are presented for scientific review. The six-vertex classification concerns labelled simple graphs and the specified motion model. The paper’s count of 28 components differs from a published lower bound of 30. The verification packages include an independent motion certificate. The geometric results alone establish neither chemical stability nor universal IUPAC completeness.

## Choose an edition

| Edition | Where to start | Editable files |
| --- | --- | --- |
| [9 December 2026 · 16 pages](original/) | [Core argument, examples and proposed resolution of the count discrepancy](original/manuscript.pdf) | [LaTeX and figures](original/manuscript-source.zip) |
| [10 December 2026 · 119 pages](companions/) | Intermediate draft and early chemistry studies inside the [cumulative package](companions/research-package.zip) | Included in that ZIP |
| [14 December 2026 · 1,119 pages](integrated/) | [Extended treatment, mathematical results and chemistry appendices](integrated/manuscript.pdf) | [LaTeX and six figures](integrated/manuscript-source.zip) |

The 15 December geometry studies are separate from the integrated PDF. The dates and page numbers identify the version used in a citation. The drafts retain their original project byline. M. Reale, Ph.D., directed the work at Graviterra in collaboration with ChatGPT Astra.

## Verification packages

| If you want to check | Download |
| --- | --- |
| The six-vertex claim, its motion certificates and the original applications | [Original research package](original/research-package.zip) · [Guide](original/) |
| The companion studies and intermediate calculations | [Cumulative research package](companions/research-package.zip) · [42 nested ZIPs and hashes](companion-index.csv) |
| The expanded strip theorem and the 21-carbon count | [Integrated draft and cage evidence](integrated/cage-proofs.zip) · [Guide](integrated/) |
| Additional molecular examples, earlier computations and controls | [18 supplementary packages](supplements/) · [Original and distributed hashes](supplements/provenance.csv) |
| The location and digest of a verification file | [Verification records and additional readbacks](verification-records.zip) |
| Standalone study data, calculations and Lean sources | [97 study packages](../research-notes/packages/) · [Study checksums](../research-notes/packages/SHA256SUMS) |

The records ZIP contains an index of **7,905 distinct files** from the inspected manuscript study and cumulative archives. Each row records a representative source location and the corresponding distribution location. The index includes code, data and logs. It excludes editorial text, typesetting sources, PDFs, package containers and checksum files, which have separate inventories. It includes copies of 108 records needed to complete this mapping. The historical checkpoint records the status on its own date.

## Check a download

Use [SHA256SUMS](SHA256SUMS) to verify this directory. For one file, compare its SHA-256 digest with its line in the list. If you have the whole directory, run the following inside it.

~~~sh
sha256sum --quiet -c SHA256SUMS
~~~

Extract each package into a different empty directory. Check its own manifest there and read its guide before running a computation. Original PDF and editable source downloads preserve their bytes. The portable evidence packages abbreviate local paths, remove personal archive metadata where necessary and update navigation and manifests. Source digests remain available for provenance.

A checksum verifies the bytes you received. A recorded run shows what happened under its specified conditions. The formal statements cover their explicit hypotheses. The [study library](../research-notes/packages/) supplies individual replays. Avoid whole-project builds. Any Lean compilation requires an enforced aggregate memory bound on the complete process tree.
