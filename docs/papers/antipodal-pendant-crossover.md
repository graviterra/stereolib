# One methylene reverses the descriptor of a distant exocyclic alkene

Two cyclobutane homologues give an ordinary **Z** and **E**, respectively, for the same specified pairing of alkene carriers. In both structures the opposite ring carbon bears H and a chain terminating in CH(F)Cl. Both tetrahedral frames are held fixed. The difference is a single methylene inserted in the side chain.

| Ring substituent | Directional isomeric SMILES | Central bond | Deciding sphere |
| --- | --- | --- | --- |
| –CH₂–CH(F)Cl | `F/C(Cl)=C1/C[C@@H](C[C@@H](F)Cl)C1` | Z | 4 |
| –CH₂–CH₂–CH(F)Cl | `F/C(Cl)=C1/C[C@@H](CC[C@@H](F)Cl)C1` | E | 5 |

These are calculated assignments for specified molecular graphs. The comparison across homologues preserves carrier identities by their ring, hydrogen and tether positions. It describes how the assigned letter changes across constitutions. No physical bond rotation or chemical interconversion enters the construction.

## Why there is exactly one crossover at every even ring size

Take an otherwise methylene ring of size $2k$, $k\ge2$. Let $A$ be its alkene carbon, double-bonded to an exterior carbon bearing Cl and F. At the opposite carbon $B$, put H and a chain of $L\ge0$ methylenes followed by CH(F)Cl. Call its terminal stereocentre $D$. Fix the alkene pairing, the handed order of the two indexed ring neighbours, tether and H at $B$, and the handed order of Cl, F, tether and H at $D$. Use ordinary isotope composition.

Starting along either arm from $A$, the retained CIP digraph contains a real occurrence of $B$ at distance $k$. Reorient the edges there to assign its auxiliary hand. The incoming ring ray $I$ leads to the real $A$. The onward ray $O$ leads to a terminal duplicate of $A$. Both rays run through $k-1$ methylenes. On reaching $A$, the incoming ray continues to carbon neighbours on the other arm and across the alkene. The duplicate on the onward ray has no children.

Write $T$ for the pendant ray and $t=L+1$ for its distance to $D$. The continuing methylene row is (C,H,H). The terminal donor presents (Cl,F,H). When $t<k$, that halogenated row outranks both methylene rows. When $t=k$, it also outranks the carbon children at the real root and the empty row at the duplicate. When $t>k$, the methylene row falls between those two root rows. H is last in every case.

| Length | Strict order at either occurrence of $B$ |
| --- | --- |
| $0\le L<k$ | $T>I>O>\mathrm H$ |
| $L\ge k$ | $I>T>O>\mathrm H$ |

Reflection about $A,B$ matches the two arm constitutions, closure depths, isotope data and types of stereogenic units. There is no subsidiary alkene. The two occurrences of $B$ exchange the physical ring neighbours serving as $I$ and $O$, so the first auxiliary hands are opposite. Each arm subsequently encounters the **same physical** $D$. Its elemental order Cl > F > C > H gives the same auxiliary hand in both occurrences. At sphere $k+L+1$, exactly one arm pairs like with its own reference. Rule 4b selects that arm. The exterior alkene carbon selects Cl by Rule 1a. This gives ordinary E/Z throughout.

Increasing $L$ from $k-1$ to $k$ exchanges exactly two rays at each occurrence of $B$, so the two reference hands trade places. The terminal hand stays fixed. The other ring arm therefore wins, and the letter switches. The two rows in the table exhaust all lengths. Inverting either input tetrahedral frame at fixed length likewise exchanges the winner. Inverting both preserves it.

**Consequence for local assignment.** Even for cyclobutane, a fixed radius around the alkene cannot suffice to read all necessary stereochemical inputs. For any proposed radius, lengthen the tether until $D$ is outside it. Invert only $D$. The pair has identical constitution throughout, identical tetrahedral inputs inside the radius, and the same entered alkene pairing, yet it gives opposite ordinary E/Z letters. The distance is a shortest-path distance in the molecular graph. It does not describe a through-space interaction.

## Relation to previous work

Mata and Lobo developed the reference-descriptor comparison used here. Blue Book P-92.5.2.1 gives the pairing procedure and P-92.5.2.2 example 3 uses occurrence-specific auxiliaries on a ring. Its exocyclic bromomethylidene–propylcyclobutane in P-93.5.1.4.2.2 example 2 provides a close comparison with an achiral propyl group and a seqCis descriptor. The result derived above is the exact tether-length threshold and the unbounded distance at which an ordinary E/Z assignment can depend on one side-chain hand in this family. [Mata and Lobo, 2005](https://doi.org/10.1016/j.tetasy.2005.05.037) · [IUPAC sequence rule](https://iupac.qmul.ac.uk/BlueBook/P9.html#920502) · [IUPAC cyclobutane example](https://iupac.qmul.ac.uk/BlueBook/P9.html#930501040202)

Marshall and Lewellyn’s experimental [10.10]betweenanene has two equal bridges spanning its double bond. Their footnote 8 addresses the resulting descriptor difficulty. Their example and these homologues both require keeping track of which physical attachments are paired across the alkene. Here the stereogenic side chain supplies a strict winner through a different construction. [Marshall and Lewellyn, 1977, footnote 8](https://doi.org/10.1021/ja00452a057)

## Molecular replay

The test constructs the two tetrahedral frames and alkene pairing independently of their final descriptors. It uses rings of 4, 6, 8, 10, 12 and 14 carbons, with 53 distinct ring/tether combinations including lengths through 32 methylenes. All four tetrahedral settings, both alkene pairings and two atom numberings give 848 physical-frame records. The public reader checks the sphere and deciding rule. RDKit 2025.09.6 and stock Centres 1.0 check the final bond descriptor. The two programs share CIP implementation history. Their agreement tests the derivation against software. [Molecular replay](../../validation/ring-chronology/check_antipodal_pendant_donor.py) · [Pinned Centres source](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804)

The directional SMILES require a stereo reader that retains interdependent stereogenic units. RDKit 2025.09.6 with modern stereo perception retains both ring and bond inputs. Its legacy SMILES perception drops the ring hand and alkene pairing in these examples. The explicit-frame records bypass that input loss. The replay also exercises missing geometric and tetrahedral information.

The reader additionally accepts sparsely placed pendant donors on mirrored ring arms with matched fixed internal alkene geometry. A real observed tetrahedral donor must have four strictly ranked constitutional carriers in the retained digraph. There must be a single donor on each arm in each occupied sphere. Equivalent sibling branches containing donors, missing required hands, or multiple donors in a sphere can require further comparisons and cause this stage to withhold assignment. A separate panel covers 96 non-antipodal cases and three such limits. [Reader](../../tools/exocyclic_ring_priority.py) · [Sparse and out-of-scope controls](../../validation/ring-chronology/check_sparse_exocyclic_pendant_donors.py)

With Python 3.11, RDKit 2025.09.6, Java 17, and CP set to the compiled stock Centres core and Guava 13.0, run the following from the repository or extracted supplement.

```sh
mkdir -p tmp/classes
python3 validation/ring-chronology/check_antipodal_pendant_donor.py --export-centres tmp/pendant.tsv
python3 validation/ring-chronology/check_sparse_exocyclic_pendant_donors.py
javac --release 17 -cp "$CP" -d tmp/classes validation/ring-chronology/{CentresProbe,MixedRingOrderOracle}.java
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/pendant.tsv
```
