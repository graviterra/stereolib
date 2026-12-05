# What a terminal alkene partner hides from a ring donor

In the saved cationic fluoro ring, Jmol 14.29.17 assigns the shared donor's incoming carbon ray second under Rule 1a. Either complete construction in the repository ranks it first. The donor is atom 2 on the ring 0–4–5–2–7–6–0. Atom 0 is double bonded to atom 1, which bears F and H. All identifiers below start at zero. [Molecular graph and original donor orders](../../PendantDonorTransfer.lean)

## The first different comparison

Jmol's `getAtomChiralityLimited` gives the other alkene carbon the role of parent during an endpoint ranking. The root's `setNode` then creates a terminal double-bond duplicate for that parent. When `addReturnPath` builds an auxiliary tree at atom 2, the original parent has no initialized children. The return traversal stops at the root. The duplicate represents carbon, but supplies no branch extending to F. On the path 2–5–4–0–1–F, the missing fluorine is five bonds from the donor. The same F atom remains available when Jmol ranks atom 1's own exterior ligands. [Instrumented replay against the pinned source](../../check_alkene_partner_visibility.py)

| Cationic fluoro ring, original coordinates | Order at donor via atom 5 | Order at donor via atom 7 | Winning ring arm | Bond |
| --- | --- | --- | --- | --- |
| Stock Jmol with observation enabled | 8,5,7,16 (R) | 8,7,5,16 (S) | 4 | seqCis |
| Restore the partner and count the C=C once | 5,8,7,16 (S) | 7,8,5,16 (R) | 6 | seqTrans |
| Restore the partner and retain both π copies | 5,8,7,16 (S) | 7,8,5,16 (R) | 6 | seqTrans |
| Count once and give only the donor's copy of F atomic number 6 | 8,5,7,16 (R) | 8,7,5,16 (S) | 4 | seqCis |

The interventions operate on the copied return path at this donor. The trace checks both real exterior children of atom 1, their atomic numbers and the presence of the reverse π duplicate under retention. Jmol uses the same coordinates, far-end fluorine and stereochemical routines throughout. Atom 14 wins over H at the far end by Rule 1a in every row. Rule 5 on the ring end converts the opposite donor hands into the winning ring arm. Restoring the real partner under the counted-once convention also reproduces the methyl control's original seqCis. Under retention, that methyl control instead gives seqTrans. With a neutral fork, the same interventions reproduce the two different Rule 4b outcomes for the fluoro ring. The trace checks both donor orders, hands, deciding rules, winning atoms and endpoint labels. The stock binary was run separately from the observational build.

The control varies the donor hand and far-end geometry independently to distinguish a missing branch from a sign error. For each of the four saved rings, the checker uses the original and reflected configurations, interchanges the donor's two ring-neighbour positions independently, and interchanges the positions of the two far-end substituents independently. This gives 32 inputs in each of five modes, or 160 bond readings. The coordinate interventions test parity and face selection on both sides of the identified comparison. Complete trace and replay instructions (private checkpoint; not distributed)

## Can another calculation recover the missing information?

Attach hydroxymethyl (–CH₂OH) or methoxy (–OCH₃) to atom 1. These constitutional isomers have the same formula, charge and atom count within each pair, and the same complete table of rational coordinates. The hydroxymethyl carbon or methoxy oxygen outranks H at the far end in every case. On the near side both isomers give the same ordered tree when the opposite carbon is visible only as its terminal duplicate. The comparison includes every remaining occurrence's construction history, atom record, bond order and number of children. The child counts recover the ordered branching structure from the preorder list.

| Ring and far substituent | Formula | Both copies retained | Bond counted once | Centres 1.0 | Stock Jmol | Public reader |
| --- | --- | --- | --- | --- | --- | --- |
| Neutral, hydroxymethyl | C₁₇H₃₂O | E | E | E | E | E |
| Neutral, methoxy | C₁₇H₃₂O | Z | E | E | E | unassigned |
| Cationic, hydroxymethyl | C₁₅H₂₇O⁺ | seqTrans | seqCis | seqCis | seqCis | unassigned |
| Cationic, methoxy | C₁₅H₂₇O⁺ | seqTrans | seqTrans | seqTrans | seqCis | seqTrans |

The table uses the original coordinates. The public endpoint was exercised on each reflection and in both endpoint orders. Centres independently ranked both endpoint orderings, and Jmol read explicit V3000 coordinates and charges. Isomer export (private checkpoint; not distributed) · Centres readings (private checkpoint; not distributed) · Jmol readings (private checkpoint; not distributed)

The neutral pair distinguishes the two isomers under retention. The cationic pair distinguishes them under counting once. For either fixed convention there is consequently no function of the terminal-only near-end tree, even supplemented with the complete atom inventory, far-end order and coordinates, that reproduces all assigned whole-bond readings of that full construction. The witnesses use supported explicit molecular graphs. Their coordinates are test configurations for the orientation predicates. [Molecular constructions and proof](../../AlkenePartnerVisibility.lean)

This identifies an implementation cause for the fluoro discrepancy and a concrete information requirement for agreement with either full model. Selecting a universal IUPAC construction for cases where the two full models disagree remains a separate chemical question. [Earlier source comparison](core-copy-reroot.md) · [IUPAC Blue Book, stereochemical specification](https://iupac.qmul.ac.uk/BlueBook/P9.html)

The instrumented reader accepts `--cases PATH`, a SHA-pinned coordinate export from [CoreCopyControl.lean](../../CoreCopyControl.lean). Generate that export only after preparing its imports under the [bounded build procedure](../../../../BUILDING.md). The earlier saved export and traces are private evidence and are not distributed. The Jmol jars are obtained separately at the pinned versions used by the other public readers.
