# Two carbon-13 labels turn a cage enantiomer pair into diastereomers while both alkene ends tie

In a cage with four equal carbon paths spanning a C=C, put one ¹³C in each of two opposite paths, at matching positions. At each alkene carbon its two attachments see identical isotope environments. Yet the marked paths tell us which left attachment goes with which right attachment. Their ends can lie on the same or opposite sides of the C=C. We constructed both geometries with matching configurations at all four tetrahedral junctions. Removing the two labels makes the configurations mirror images. Keeping them gives two diastereomers with identical isotope priority at each alkene end. RDKit 2025.09.6 with legacy stereo perception writes one canonical isomeric SMILES for the pair. With newer perception enabled, the two deposited SDFs give distinct strings. Direct conversion of their coordinates to Standard InChI distinguishes them. [Same-side coordinates](data/coupled-isotope-cage/cis.sdf) · [Opposite-side coordinates](data/coupled-isotope-cage/trans.sdf)

James A. Marshall and Morris Lewellyn isolated the cis and trans forms of bicyclo[10.10.0]docos-1(12)-ene in 1977. They pointed out in footnote 8 that ordinary E/Z could not distinguish the pair with equal bridges. In their compounds, following either bridge identifies its other end. In our four-path cage, every left junction leads to **both** right junctions. Isotope substitution creates the pairing that a bridge supplies by connectivity in their example. Their compounds were isolated. The four-path structures here are computational models. [Marshall and Lewellyn, *JACS* **99**, 3508–3510, footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) · [DOI](https://doi.org/10.1021/ja00452a057)

## The rule for any number of labels

Each alkene carbon connects through two equal saturated carbon tails to two junctions. Tail lengths differ between ends, which gives a numbering-independent choice of the shorter-tail end as the left. Each left junction connects to each right junction through one unbranched carbon path. These four paths have equal length and disjoint interiors. The only isotope substitutions are ¹³C at interior path sites on a uniform light-carbon background.

Write the ¹³C positions on each path as a binary word read from left to right. Arrange the four words as a matrix with rows `(a,b)` and `(c,d)`. For illustration, consider paths with just one interior carbon. Here 1 means that carbon carries ¹³C.

| Rows of the matrix | What the two labels or fewer determine |
|---|---|
| `10 / 00` | One label selects its own row and column. The senior attachments give ordinary E or Z. |
| `10 / 10` | Both labels select the same column. The rows can be exchanged while the columns stay fixed. This exchanges the alkene frames at this level of description. |
| `10 / 01` | Both ends tie. The marked paths pair the attachments. Only a simultaneous row and column exchange preserves the marks, and it preserves their same-side or opposite-side relationship. |

**How to rank a pair of attachments.** At the left, sort the two path words of each row in decreasing lexicographic order. Compare the rows one sphere at a time, reading one bit from each path before advancing to the next sphere. At the right, reverse all words and do the same with the two columns. Before the far junction, the two branches of each attachment have the same constitution. At the first sphere where they differ, the heavier isotope takes precedence. If they agree up to that sphere, their internal order makes no difference there. The complete comparison uses at most the interior length of a path. If the ordered words agree throughout, an exchange of the two attachments extends to a symmetry of the entire isotope-labelled graph, either fixing or exchanging the opposite pair. This settles the tie beyond the far junction as well. Fable pointed out a diagnostic example. A row containing `10,10` beats a row containing `11,00` because the first isotope sphere compares `1,1` with `1,0`. Reading one entire path first gives the wrong result. [IUPAC Sequence Rule 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203) · [Molecular comparator replay](../../validation/ring-chronology/BalancedIsotopePairing.lean)

**Why the cases exhaust the family.** The unique double bond and unequal tail lengths fix its ends. Choosing whether to exchange each pair of junctions determines the entire permutation of the carbon skeleton, because each junction pair has a unique connecting path. A row exchange or a column exchange by itself reverses the frame. Their product preserves it. There are consequently three cases.

| Symmetry of the labelled skeleton | Result | Indexed patterns for *s* possible path words |
|---|---|---:|
| Only the identity | Both ends rank strictly by isotope | *s*⁴ − 3*s*² + 2*s* |
| Only the identity and the simultaneous exchange | Both ends tie. The two frames remain distinct | *s*(*s* − 1) |
| Includes a single row or column exchange | The frames are equivalent when only connectivity and isotopes are considered | 2*s*² − *s* |

The middle case occurs **exactly** when `a = d`, `b = c`, and `a ≠ b`. We call this the checkerboard pattern. The lexicographically larger word occupies two paths that form a matching. The relationship of the attachments connected by those paths survives every renumbering. We report it as *cis* or *trans* relative to that matching, a geometric convention. Ordinary E/Z requires separate ligand priorities at the two ends. [IUPAC definition of Z and E](https://iupac.qmul.ac.uk/BlueBook/P9.html#920401)

For *h* interior sites, *s* = 2ʰ. Choosing the two distinct words determines a checkerboard up to relabelling, giving *s*(*s* − 1)/2 distinct isotopic constitutions of this type. A single row or column exchange fixes *s*² patterns apiece, with *s* constant matrices in their intersection. The remaining count follows by subtraction. Every nonidentity exchange pairs matrix entries. Its invariant patterns have even total isotope count, so **every odd number of ¹³C labels gives strict isotope rankings at both ends**. With exactly two labels, a checkerboard requires opposite paths marked at the same position measured from the shorter-tail end.

## What happens when the junctions also carry stereochemistry?

Give each junction a local sign using the neighbor order hydrogen, tail, path to opposite port 0, path to opposite port 1. Simultaneously exchanging the ports moves each junction to its partner and reverses the last two neighbors. It preserves the four tetrahedral configurations **exactly when the signs oppose one another at each end**. Four of the sixteen indexed sign assignments satisfy this condition. The simultaneous exchange then interchanges the carriers at each end while preserving the entire configured frame. A single-ended exchange is already excluded by the marks. This explains how a distinction between the two frames can survive even when the four junction configurations are known.

We tested every sign assignment on the cage below, explicitly supplying both alkene frames to RDKit. In the four symmetry-preserving cases it returned no alkene CIP code and serialized the two frames identically. In all twelve others it assigned opposite E/Z letters and produced different isomeric SMILES. These sixteen are configurations of an indexed graph. The count includes symmetry-related presentations. [Exhaustive junction replay](../../validation/ring-chronology/check_balanced_isotope_pairing.py)

## The unlabelled parents are enantiomers. The labelled products are diastereomers.

For those four junction assignments, reflection reverses all four junction signs and preserves which attachments lie on the same side of the C=C. On the unlabelled skeleton, exchanging just the left ports takes each left sign to its opposite partner and reverses the order of the two path neighbors at each right port. It therefore reverses all four junction signs **and** exchanges the alkene frames. This permutation identifies the mirror of one frame with the other frame. Every frame-preserving permutation retains the signs, so neither frame is equivalent to its own mirror.

Now put ¹³C at identical indexed sites on opposite paths of both structures. This choice of sites matters. The permutation that related the parents by reflection would move the two labels onto the other two paths. Only the identity and simultaneous port exchange survive. Both preserve the frame and all four junction signs. Consequently the labelled structures remain distinct, each has its own mirror, and neither is the mirror of the other. This gives four configurations arranged in two enantiomeric pairs. The reasoning applies to every nonconstant checkerboard with opposing junction signs at both ends. [Machine-checked frame and reflection theorems](../../validation/ring-chronology/BalancedIsotopePairing.lean) · [IUPAC definition of diastereoisomerism](https://goldbook.iupac.org/terms/view/D01679)

We also reflected every coordinate through a plane, cleared all stereo tags and read stereo again from 3D. With the labels removed, the Standard InChIKey of each frame equalled that of the other frame’s mirror. With the labels restored, all four keys differed. The table gives their stereo-sensitive second blocks. All eight keys share the first block `GVNUCUFAMVUEQK` and final `N`. The frame names in the unlabelled column track which coordinate file was used. [Coordinate reflection replay](../../validation/ring-chronology/check_balanced_isotope_pairing.py)

| Coordinates | Unlabelled | Two ¹³C labels |
|---|---|---|
| Same-side model | `NQDCLSSWSA` | `BCLFTFELSA` |
| Mirror of same-side model | `SYSFULEGSA` | `UJLUFJMLSA` |
| Opposite-side model | `SYSFULEGSA` | `BRTQYPIESA` |
| Mirror of opposite-side model | `NQDCLSSWSA` | `VISLXCQVSA` |

## A reproducible serialization collision

The two deposited models have five-bond tails at the left, six-bond tails at the right and three-bond paths between junctions. Both have 32 carbons, including two ¹³C atoms, and 56 hydrogens. We embedded the same four junction configurations with RDKit ETKDGv3, using seeds 1990 and 1992, and optimized both with MMFF to convergence. Two temporary mass tags on the selected tail carbons specified the requested frame during embedding. We removed them before assigning the final structures. With the same four neighbor orders in both files, all four signed tetrahedral volumes retain their signs. The two matched tail bonds, projected perpendicular to the double bond, have positive dot product for one conformer and negative for the other. Experimental accessibility and interconversion rates remain unknown.

| Input to RDKit 2025.09.6 / Standard InChI | InChIKey |
|---|---|
| Same-side 3D SDF | `GVNUCUFAMVUEQK-BCLFTFELSA-N` |
| Opposite-side 3D SDF | `GVNUCUFAMVUEQK-BRTQYPIESA-N` |
| Molecule read back from their shared canonical isomeric SMILES | `GVNUCUFAMVUEQK-XTQSROKLSA-N` |

Both supplied frames give the following canonical isomeric SMILES. Reading that string back loses the distinction present in the two SDFs.

```text
C1CCC2=C3CCCC[C@@H]4CC[C@@H](CCCCC2)C[13CH2][C@H](CCCC3)CC[C@@H](CC1)C[13CH2]4
```

There is also a difference between storing a Standard InChI string and reconstructing a molecule from it. Generating a key directly from each InChI string preserves the two distinct keys above. Reading those same strings into RDKit with `MolFromInchi` and regenerating the keys gives the third key for both. In contrast, randomly renumbering the atoms of the two SDFs twelve times each preserves their respective direct keys and the measured pairings. The coordinate files therefore supply a replayable record of the difference.

The coordinate reader recovers the pairing directly from graph connectivity, isotope placement and the four projected tail bonds. It also reports strict isotope E/Z when both ends rank. For a tie, its output describes what the isotope pattern determines. The separate junction replay tests the effect of adding tetrahedral stereo. [Reader](../../tools/balanced_cage_stereo.py)

```sh
python tools/balanced_cage_stereo.py docs/papers/data/coupled-isotope-cage/cis.sdf
python tools/balanced_cage_stereo.py docs/papers/data/coupled-isotope-cage/trans.sdf
python validation/ring-chronology/check_balanced_isotope_pairing.py
```

Lean checks the port-symmetry classification, the odd-count implication, the renumbering invariance of the pairing and the oriented-junction condition. The reduction of molecular isotope comparisons to ordered spheres is the hand argument above. Four concrete molecular cases also run against the repository comparator from both fresh and partner-entered histories. RDKit matched the predicted isotope assignment for all 69,904 indexed patterns with one through four interior sites per path, tested in both frames (139,808 assignments) with the junction stereo unspecified. The two deposited conformers exercise the separate 3D reader, including twelve random atom renumberings each. The general claim concerns this four-path family. The collision is specific to the tested software workflow. [Lean proofs and molecular examples](../../validation/ring-chronology/BalancedIsotopePairing.lean) · [Python replay](../../validation/ring-chronology/check_balanced_isotope_pairing.py)
