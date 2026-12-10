# Which ligand wins at each end of a cyclic alkene?

For a neutral monocycle with one endocyclic C=C and otherwise single bonds, **one saturated graph gives the two independently rooted alkene rankings**. Replace C=C with C–C and attach a methyl to each former alkene carbon. Compare the two original exterior ligands of each end. Both winners and the first spheres at which their rankings separate are preserved. For a ring of size *r*, each decision occurs within *r* + 1 bonds, and that distance is sometimes necessary. Ring and pendant branching is unrestricted in the stated valence domain.

The [transfer and uniqueness proof](../alkene-tetrahedral-transfer.md) allows neutral C, H, N(III), O(II), S(II), F, Cl, Br and I. The sole cycle contains the two alkene carbons. There are no other multiple bonds. Since the result is strict under atomic-number comparison, isotope substitution on an existing atom does not change these priorities. The reader ranks the admitted arms without using any tetrahedral stereo tags. It reports E/Z only when an alkene carrier relationship has been supplied. Small-ring preferred-name conventions, conformational feasibility and synthetic accessibility are outside its scope.

### Why this settles a computational question

At the far alkene carbon a fresh exterior path sees two copies of the starting carbon. On the saturated graph it sees one copy and one real methyl. A real saturated carbon has at least three hydrogens' worth of atomic numbers ahead of it. If the methyl ties a real carbon, the remaining duplicate loses against the next real carbon in the same sphere. The proof handles arbitrary earlier branches by comparing ordered parent groups. This gives a way to audit a bond ranking using a tetrahedral comparison even when both alkene ends require ring returns. A saturated atom need not carry an assignable R/S letter for the pairwise result to hold.

Two small examples characterize methyl. In 1-(2-methylpropyl)cycloprop-1-ene, any larger carbon-rooted cap reverses the end ranking, as does a cap attached through an element heavier than carbon. In 1-propylcycloprop-1-ene a hydrogen cap reverses it. Thus methyl is the only universally successful constitutional cap among the neutral, saturated acyclic substituents in this domain.

### What an E/Z label can hide

For ring-cis heptyl/octyl cyclooctene, both freshly rooted ends choose their ring neighbour, giving *Z*. A single digraph started at either carbon chooses one ring and one pendant neighbour, giving *E*. No symmetry exchanges the ends. The [chain-length theorem](../double-ended-alkene-return.md) identifies the exact threshold for each reversal in the two-straight-chain family. Labels from the two directions alone can hide a double change of winning atoms.

On rings whose two straight pendants have lengths *r* − 1 and *r*, put two fluorines on the first carbon of just one pendant. Its row F,F,C wins at sphere II, while neither fluorine reaches the other end's deciding comparison. For each assumed pair of histories the following are the predicted letters for ring-cis geometry. The columns mark which pendant was fluorinated.

| History at ends 1 and 2 | Neither | End 1 only | End 2 only | Both |
|---|:---:|:---:|:---:|:---:|
| Fresh, fresh | Z | E | E | Z |
| Fresh, entered | E | Z | E | Z |
| Entered, fresh | E | E | Z | Z |
| Entered, entered | Z | Z | Z | Z |

The two single-site probes distinguish all four fixed choices. A black box that changes its policy across analogues falls outside this inference. RDKit 2025.09.6 and Centres 1.0 reproduced the mixed rows when the direction was fixed. The Centres check also compared the four individual winners against explicit expected atom identities. Fully fresh and fully entered labels in its report are reconstructed from those measured winners.

### What the evidence supports

* Across 1,728 hydrocarbon structures the 3,456 end comparisons agreed on senior ligand and first unequal sphere. In 1,216 of those the answer first appeared at *r* + 1. The independently read R/S parities of saturated structures corroborated 2,309 pair orders, in cases where the other five pairwise rankings among the four neighbours could already be read directly.
* The public reader was checked against a separate implementation that builds the original unsaturated paths. It agreed at all 3,456 hydrocarbon endpoints and 1,258 endpoints in generated heteroatom examples. Three matched controls with O, N and S also reached the bound. The geometry test covered 192 representations, recorded carrier exchange, and the archived octyl [PubChem CID 140927347](https://pubchem.ncbi.nlm.nih.gov/compound/140927347). The latter gives *Z* with strict decisions in spheres I and VIII.
* The small-ring comparisons at sizes three through seven supply geometric flags explicitly to test the algorithms. RDKit did not retain those flags from ordinary directional SMILES in this panel. At sizes eight through ten both directional SMILES geometries were retained.
* The [source audit](../alkene-end-root-sources.md) identifies a [Blue Book example assigning senior cyclic ligands at both ends](https://iupac.qmul.ac.uk/BlueBook/P9.html#930501040202). Those ends belong to separate rings. It does not adjudicate an exterior path arriving at the opposite alkene carbon. We use fresh comparisons as a stated interpretation. No official ruling on these linked-end examples is claimed. The previous [one-ended assignment](../octylcyclooctene-root-assignment.md) and the older methylene-path results establish useful precedents. The proof here covers decorated ring interiors and characterizes the unique constitutional cap.

### Use and reproduce

Run [the reader](../../../tools/monocyclic_alkene_priority.py) with Python 3.11 and RDKit. Its atom IDs are zero-based. It uses the geometry recorded on the original molecule and bounds the constitutional comparison at *r* + 1. The candidate graph is an accounting device. Choose no stereo flags on an unspecified double bond.

```sh
python tools/monocyclic_alkene_priority.py 'C1CCCCC/C(CCCCCCC)=C\1CCCCCCCC'
python validation/ring-chronology/check_alkene_tetrahedral_transfer.py
python validation/ring-chronology/check_monocyclic_alkene_priority.py
python validation/ring-chronology/check_two_ended_alkene_return.py
```

The last script compares a version-specific software behaviour. The deposited logs use RDKit 2025.09.6. Run with assertions enabled. The three Python replays require no Java or Lean installation.

For an independent Java check, use JDK 17, compiled [Centres core at aaed608](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804/core/src/main/java/com) and Guava 13.0 (jar SHA-256 `a82f12e66fe140d9180b67ba136cd5b236df77e8303f7efe29cdd20d66e740a5`). Set `CP` to the colon-separated paths of those classes and the Guava jar. From the extracted archive or repository root, run the following commands. This probe needs no Lean fixture generation.

```sh
mkdir -p tmp/alkene-classes
javac --release 17 -cp "$CP" -d tmp/alkene-classes validation/ring-chronology/CentresProbe.java validation/ring-chronology/TwoEndedAlkeneReturn.java
java -cp "tmp/alkene-classes:$CP" TwoEndedAlkeneReturn
```

On this workstation we compiled the same two sources with Eclipse JDT batch using `-17 -proc:none`. Astra agents wrote and challenged the transfer proof and checked the molecular rankings. Fable raised the question of whether an ordinary substituent could emulate a phantom atom. The surviving duplicate makes methyl work for these comparisons despite the difference between the underlying trees. No experimental reaction, external endorsement or Lean proof of the transfer is asserted.
