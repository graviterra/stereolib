# How many stereocentres can one inverted hand create?

**Subsequent correction.** The saved E refusal is now resolved. A higher molecular counterexample shows why two distinct nonmirror daughters alone do not establish an uppercase fork descriptor. The word isomorphism, single-inversion path and cut-bound proofs below retain their stated scope. [Counterexample, corrected reader and replay](fork-class-priority.md)

A single terminal inversion can give a ring alkene a Z descriptor and simultaneously make an arbitrarily long path of tetrahedral carbons stereogenic. For the mechanism in which the edit distinguishes two initially identical, singly attached ligands, there is a sharp constraint. Activating h such carbons requires at least 2ʰ eligible sites. This applies even when the rest of the molecular graph is polycyclic.

Marshall and Lewellyn isolated equal-bridge cycloalkenes in which bridge disposition distinguishes two structures while equivalent ligands prevent an ordinary E/Z description of that difference. The series here starts from a comparable priority tie, then uses a single remote hand inversion to create a strict comparison. The nested structures reported here are specified molecular graphs. The experimental isolation belongs to Marshall and Lewellyn. [Marshall and Lewellyn, JACS (1977), especially footnote 8](https://doi.org/10.1021/ja00452a057)

## The structure and the first inversion

Use a cyclodecane bearing exocyclic =C(F)Cl. On each neighbouring ring carbon attach a perfect binary tree of CH forks with CH(F)Cl terminals. Insert one methylene on each daughter edge at even depths starting at the top. These spacers make the parent and daughter directions constitutionally distinct. Hold all local frames fixed, including redundant tetrahedral tags at initially nonstereogenic forks. The ring-neighbour frames match under exchange of the arms, and Cl lies on the same side as the left carrier.

With all terminal hands equal the ring arms exchange, so the alkene has no E/Z assignment. Invert one terminal hand on the left. Its parent now has enantiomorphic daughters and becomes pseudoasymmetric. Each successive ancestor has one stereogenic daughter root opposite a nonstereogenic one, giving an ordinary stereogenic centre. Forks outside that path retain identical daughters. At the double bond the distinction between the two tree roots is already visible two bonds from the ring alkene carbon. Rule 4a favours the left carrier, giving Z. At height five the inversion therefore creates five tetrahedral assignments and one alkene assignment. This comparison concerns specified configurations under one edit. [IUPAC P-92.5, Rule 4a](https://iupac.qmul.ac.uk/BlueBook/P9.html#9205)

## Knowing which hand was inverted

At each fork, the parent direction, H and the local tetrahedral orientation put its daughters in a definite order. Equal daughters yield the same ordered pair either way. Reading in this order gives a unique binary terminal word. The reverse construction splits the word at the midpoint and reconstructs the oriented rooted ligand. Reflection both exchanges daughters and reflects their contents. Consequently the mirror is the **reverse complement** of the word.

At height h there are 2 raised to the power 2ʰ rooted configurations. At positive height a self-mirror word is determined by its first half. The words 01 and 10 are distinct self-mirror daughters. Their ordered combination 0110 is chiral and its mirror is 1001. Its top fork takes an uppercase descriptor. This example matters whenever a priority implementation classifies a fork using the chirality of the individual daughter ligands. The recursion belongs to the tradition of enumerating stereochemical trees. The ring comparison uses this representation to predict which assignment appears after a single edit. [Robinson et al. (1976)](https://doi.org/10.1016/0040-4020(76)80049-X) · [Fujita (2008)](https://doi.org/10.1246/bcsj.81.193)

In the specified frames the 2ʰ possible positions of a single inversion give 2ʰ distinct configured left trees and the same Z readout. For h ≥ 2 these one-inversion products are pairwise diastereomeric. The homogeneous right tree identifies the unedited arm, and reflection changes the total count of terminal hands of each kind. Thus a single alkene descriptor can report the activation while losing the identity of the edited terminal.

## The largest cascade and the typical one

Now allow every starting terminal word with equal weight and fix the address to invert. At the first, second and successive ancestors, the sister branch contains k = 1, 2, 4, … terminals. Conditional on the entire branch already exposed, exactly one of the 2ᵏ sister words matches the edited child *before* inversion and exactly one matches it *after*. The former creates a stereogenic site and the latter removes one. Every other sister word keeps the site stereogenic. This includes changes between ordinary and pseudoasymmetric character.

The gain, loss or neither outcomes are therefore independent across ancestors, even though the forks are nested. The expected number of newly stereogenic forks is the sum of 2⁻ᵏ over those levels and is less than 0.817 at every height. By contrast, the maximum grows indefinitely. For any fixed address the two homogeneous words are the only inputs attaining it. The exact fraction is 2 raised to the power (1 − 2ʰ). This is a statement about an equally weighted enumeration of configurations.

For example, in the height-two ring structures of formula C₂₉H₃₈Cl₉F₉, flipping address 00 gives fork letters s and R from the edited terminal towards the ring. Flipping 11 gives r and S. Both have the same Z alkene. Nine structures through height three are supplied as round-tripped isomeric SMILES. Structures (unpublished)

## The sharp bound on general molecular graphs

Let s be the edited site. At a counted tetrahedral site x, removal of x separates the ligand containing s from its initially identical, singly attached twin. Other paths in the molecule may contain cycles. Select any set of eligible vertices containing s whose membership is preserved by each twin isomorphism, for example all CH(F)Cl terminals. If the molecule contains D eligible vertices, at most floor(log₂ D) sites can activate by this mechanism. The graph also needs at least 2^(h+1) − 1 vertices for h activations.

Here is the counting argument. For each x, the complement of its source component contains x and an entire twin copy of the source component, so its size exceeds half the graph. Any two such complements intersect. Every route from s to the intersection must pass through both associated cuts, fixing their order. The later cut cannot lie in the earlier twin since its own complement would then fit into less than half the graph. Its source component therefore contains the earlier source component, the earlier cut and its twin. The eligible population doubles at each cut. A single perfect tree attached to a distinguishable cyclic core attains the eligible-site bound. The two-tree alkene has twice as many eligible sites and an additional alkene consequence. The bound counts newly stereogenic tetrahedral sites reached by this mechanism. Directions that reconnect inside the same component after removing the centre require a separate argument. Proof (unpublished) · [Lengauer and Tarjan (1979) on graph dominators](https://doi.org/10.1145/357062.357071)

## Evidence and replay

| Panel | Coverage |
| --- | --- |
| Nested fork classes | 276 equal-arm controls, all 136 ordered unequal-root-class pairs at height two, and 48 deeper controls. RDKit and stock Centres agree on 460 bonds and 1,028 additional assigned fork labels. |
| One terminal inversion | All addresses through height four and addresses 0 and 21 at height five, plus five unedited structures. The public reader resolves all 37 bonds. RDKit and stock Centres agree on all 37 bonds and all 858 fork readings, including unassigned sites. |
| Activation spectrum | All 1,050,696 directed word edits through height four. Whole-molecule RDKit checks on 2,120 directed edits through height three also find 720 on-path uppercase/lowercase changes with both endpoints stereogenic. |
| Cut bound | Direct deletion and rooted component isomorphism on every connected simple graph with at most seven vertices, across 405,549 rooted and coloured cases. Includes 2,584 positive cases on multicyclic graphs. A separate three-cycle witness attains two candidate cuts with four eligible sites. |

The reader admits configuration-preserving arm exchanges and nested comparisons for which the retained occurrences supply an earlier-rule or hand comparison. Some unequal nested trees still exceed its supported comparison cases. The graph proof and all-height induction above are mathematical arguments. The independent graph census tests the cut conditions. RDKit 2025.09.6 and stock Centres 1.0 share implementation ancestry. Neither software agreement nor this family establishes complete IUPAC nomenclature for arbitrary rings. [Reader](../../tools/exocyclic_ring_priority.py) · [Stock Centres revision](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804)

Use Python with RDKit 2025.09.6 for the structures, Python with NetworkX for the graph census, and Java 17 with CP set to the compiled stock Centres revision and Guava. The supplied TSV files contain explicit local atom and bond frames. An optional eighth field batches all fork readings on the same molecule.

```sh
mkdir -p tmp/classes
python3 validation/ring-chronology/check_nested_twin_forks.py --export-centres tmp/nested.tsv
python3 validation/ring-chronology/check_single_leaf_fork_activation.py --export-centres tmp/unmask.tsv
python3 validation/ring-chronology/check_fork_activation_spectrum.py
python3 validation/ring-chronology/check_fork_cut_bound.py
javac --release 17 -cp "$CP" -d tmp/classes validation/ring-chronology/{CentresProbe,MixedRingOrderOracle}.java
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/nested.tsv
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/unmask.tsv
```

## When the two ring paths rejoin

There is an all-size result outside the cut theorem. Put F and H at one carbon W of a saturated carbon ring of any size n ≥ 3. Put a CH(F)Cl pendant on each of the two neighbouring ring carbons, fix those two carbons to the same absolute hand, and leave every other ring carbon CH₂. Equal pendant hands make the two directions at W interchangeable. Invert just one pendant. The near-ring donors supply the same reference hand. The terminal pendant wins constitutional priority over the continuing ring branch at sphere two, including in a triangle where the latter branch sees two carbons and H. The like reference–pendant pair wins under Rule 4b and W acquires an ordinary R/S descriptor. Both ring paths remain in a single component after deleting W.

In the specified S/S near-ring frames, changing the left pendant from R to S with the right pendant R gives S at W in the generator's counterclockwise frame and R on reversing that frame. The comparison also covers opposite hands at the two near-ring donors. For each arm record whether its pendant hand is like its near-ring hand. If just one arm is like, it wins by Rule 4b at sphere two. If both arms have the same likeness and their near-ring hands match, the arms are identical. If both have the same likeness and their near-ring hands differ, the arms are enantiomorphic. All like/unlike comparisons then tie, and Rule 5 selects the R near-ring donor in sphere one, giving lowercase r/s at W. Across all four donor hands, both W frames and two atom orders, there are 1,152 presentations on 18 ring sizes through 64. They yield 576 ordinary assignments, 288 pseudoasymmetric assignments and 288 certified equalities. Proof and triangle check (unpublished) · [Executable study](../../validation/ring-chronology/check_rejoining_fork_activation.py) · [IUPAC Rule 4b](https://iupac.qmul.ac.uk/BlueBook/P9.html#920502)

```sh
python3 validation/ring-chronology/check_rejoining_fork_activation.py --export-centres tmp/rejoining.tsv
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/rejoining.tsv
```

## Formal result and adversarial reviews

Lean checks the exact path statement at every finite height in the ordered-fork model. It proves that every address starts inactive in a homogeneous tree and that after one inversion an address becomes active if and only if it is a proper ancestor of the edited leaf. The chemical interpretation of an active fork, CIP priority in the rejoining family, the general graph bound and the probability law have separate written proofs. [Lean theorem](../../TetraStereo/Combinatorics/SingleLeafForkActivation.lean)

The referee record includes direct component enumeration, an alternative sampling law with a different numerical prediction, and a reproducible nested alkene for which the reader withholds a chemically assigned E. Cut and rejoining proof (unpublished) · Sampling audit (unpublished) · CIP reader audit and counterexample (unpublished)
