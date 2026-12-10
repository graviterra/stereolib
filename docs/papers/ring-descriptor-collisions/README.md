# Different ring configurations with identical complete CIP descriptor sequences

[Full derivation and tables](../complete-ring-descriptor-collisions.md)

Two configurationally distinct octachlorocyclooctanes give **RRSSRRSS** in the same numbering. The chlorine face populations are 6:2 and 4:4. For larger rings, a finite set of local priority comparisons proves that an entire family retains identical uppercase assignments. At 240 carbon atoms the family contains 108 pairwise diastereomers. The result concerns molecular graphs with specified local geometry. No preparation, stability, historical priority or identical preferred IUPAC names is claimed.

[Which configurations are chiral?](../chirality-from-ring-descriptors.md) gives a second construction. A single 240-letter assignment and a 96:144 face split fit 10 achiral configurations and 100 enantiomer pairs. [Recovering the ring from relative faces](../ring-configuration-recovery.md) proves when one additional indexed descriptor resolves the remaining ambiguity. The eight-site precedent is [Mayfield, Lowe and Sayle’s 2017 ACS presentation, slide 27](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27).

The [complete 48-carbon inverse](../exact-48-ring-descriptor-inverse.md) contains 1,287 distinct configurations. Eleven adaptive adjacent cis/trans comparisons or fifteen fixed adjacent comparisons distinguish them all. The [octagon plans](../minimum-octagon-face-observations.md) and [known-weight proof](../weight-constrained-ring-observations.md) give optimal panels for related settings.

The [all-size classification](../ring-recovery-criterion/README.md) gives the exact symmetry criterion for ambiguity on any H/halogen ring and proves that one virtual carbon-13 mark suffices to recover its configuration from recalculated descriptors.

## Replay the calculations

From the repository root or the extracted reproduction package, run the following with Python 3.11, RDKit 2025.09.6 and assertions enabled.

```sh
python validation/ring-chronology/check_complete_ring_descriptor_collisions.py
python validation/ring-chronology/check_ring_chirality_fibres.py
python validation/ring-chronology/check_ring_cip_inverse_count.py --rdkit
python validation/ring-chronology/check_ring_face_panel_48.py
python validation/ring-chronology/check_weighted_ring_face_panels.py
```

The first program checks every indexed configuration from three through ten carbons, all eight possible contexts for a 24-site block and every arrangement of up to four blocks against RDKit. It also reads the [five coordinate files](structures), verifies their chlorine faces, and compares the CIP assignments against [saved Jmol output](structures/jmol-14.29.17.txt). The coordinate files are geometric encodings of configuration. They are not energy-minimized conformers. Files number atoms as ring carbons, chlorines, then hydrogens, with each group in the same locant order.

The second program checks the two methyl octagons from the 2017 presentation, all local comparisons and marker alignments of the mixed-chirality construction, and the 240-site achiral example and its two chiral counterparts. It also recovers every indexed CHCl configuration from three through ten carbons using relative faces and, where needed, an indexed uppercase descriptor.

The proofs for [joint descriptor counting](../joint-branched-ring-stereo.md) and [stereogenic side chains](../stereogenic-side-chain-priority.md) are supporting studies. Run their independent molecular controls with

```sh
python validation/ring-chronology/check_joint_branched_ring_stereo.py
python validation/ring-chronology/check_stereogenic_side_chain_priority.py
```

## Independent molecular replay with Jmol

Use JDK 11 or later with single-source-file launching. This run used JDK 25. Obtain [Jmol 14.29.17](https://repo.maven.apache.org/maven2/net/sourceforge/jmol/jmol/14.29.17/jmol-14.29.17.jar) and its [matching source archive](https://repo.maven.apache.org/maven2/net/sourceforge/jmol/jmol/14.29.17/jmol-14.29.17-sources.jar). From the root, with the downloads in the directory named by JARS, run

```sh
set -eu
JARS=/absolute/path/to/downloads
scratch=$(mktemp -d)
(cd "$JARS" && printf '%s\n' \
  '6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07  jmol-14.29.17.jar' \
  '6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9  jmol-14.29.17-sources.jar' | sha256sum --check)
unzip -p "$JARS/jmol-14.29.17-sources.jar" org/openscience/jmol/app/JmolData.java > "$scratch/JmolData.java"
cd docs/papers/ring-descriptor-collisions/structures
java -Xmx384m -Djava.awt.headless=true -cp "$JARS/jmol-14.29.17.jar" "$scratch/JmolData.java" -nos read.spt > "$scratch/jmol.log" 2>&1
grep -E '^(CHECK |FINISHED$)' "$scratch/jmol.log" > "$scratch/assignments.txt"
diff -u jmol-14.29.17.txt "$scratch/assignments.txt"
```

Jmol reads Cartesian geometry and explicit bonds. It receives no input descriptor or stereochemical wedge flags. Both molecular implementations agreed at all 112 ring carbons across the five files. The 24-site block theorem rests on the proof and finite window certificate, beyond these molecular examples.

## Manuscript context

The longer ring stereochemistry manuscript (unpublished) places this result alongside the study of bridge attachments by [James A. Marshall and Morris Lewellyn](https://doi.org/10.1021/ja00452a057). They distinguished two experimental bridge arrangements about an alkene with constitutionally identical bridges. Our saturated-ring examples have fully assigned tetrahedral priorities. The shared question is which configurational information survives the descriptor assignment.
