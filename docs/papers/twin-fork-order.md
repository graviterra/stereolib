# A ring alkene distinguishes an attached chain from its mirror

Take two stereochemical chains of the same constitution and compare their configurations at corresponding positions. A single ordinary E/Z descriptor on a ten-carbon ring can distinguish exact agreement from every other pattern. Reversing two specified tetrahedral configurations changes the criterion: E can instead signify either exact agreement or inversion at every position. The number of stereocentres on each chain is arbitrary.

## The three chemical outcomes

The ring has an exocyclic =C(F)Cl group. Each immediate ring neighbour bears H and a pendant carbon. Call this pendant carbon a fork: it has four bonds, to the ring, H and two constitutionally identical chains. Each chain consists of a common spacer of $L\ge0$ methylenes, then $m\ge1$ copies of –CH(F)–CH₂–, ending in Cl. A word gives the local tetrahedral configurations of its CH(F) sites in chain order, in a fixed neighbour frame. All molecules in a comparison use the same ordinary isotopes.

The left fork carries chains with words $u,v$. The right fork carries $u,\bar u$, where the bar inverts every bit. Pair the external Cl with the left ring arm on the same side of the double bond. Specify the two near-ring tetrahedral configurations so that exchanging the arms of the ring matches their local frames. With the fork frames likewise matched, the outcome is:

| Relation between $u$ and $v$ | Left fork | Right fork | Alkene outcome |
| --- | --- | --- | --- |
| Agree everywhere | Nonstereogenic | Pseudoasymmetric | E by Rule 4a |
| Disagree everywhere | Pseudoasymmetric | Pseudoasymmetric, same configuration | Equivalent arms, no E/Z |
| Agree in some positions and disagree in others | Chiral stereogenic | Pseudoasymmetric | Z by Rule 4a |

For $u=01$, compounds with $v=01,10,11$ give the three rows in order. Their formulas are all C₂₉H₄₂Cl₅F₉. Their left and right fork letters are respectively (unassigned, r), (r, r) and (R, r) in the entered frames. The substitutions and geometries are given as round-tripped isomeric SMILES in the companion data file observations/two-bit-examples.tsv.

In the middle row, reversing the entered alkene carrier pairing represents the same stereoisomer. Complementarity creates an actual configuration-preserving exchange of the arms. The whole molecule can still be chiral: the two constitutionally identifiable near-ring stereocentres have the same absolute hand, and any constitutional correspondence preserves their unordered pair. For the $01,10$ example the two carrier encodings also gave the same canonical SMILES, distinct from that of the explicit mirror.

Inverting just the last CH(F) on the test chain in that middle row, with $m\ge2$, creates the Z assignment. Both fork frames and the alkene geometry stay fixed. The altered hand is $L+2m+1$ bonds from the ring alkene carbon, although the decisive distinction between the two forks occurs in sphere **two**. Distance counts bonds of the molecular graph. This result concerns specified stereochemical structures.

## How the comparison works

Changing only the local configurations leaves both ring arms matched in constitution, closure history and isotope content. There is no subsidiary alkene. The first ring neighbours are ordinary stereogenic units on both sides. Each twig donor has four constitutionally distinct ligands. In particular its inward and outward carbon routes eventually separate at a chain terminus or at the branched attachment. The inward component also contains the entire sister twig. The rooted, saturated trees have no closure ambiguities. Matching positions therefore receive the same constitutional ranking permutation in the two twigs, even when their auxiliary letters differ from the symbols used to enter their physical frames.

A fork's twig ligands are identical when their words agree, enantiomorphic when the words complement, and diastereomorphic otherwise. To see exactly how CIP detects the difference, let $d_i=u_i\oplus v_i$. Each chain has a unique first donor. The Rule 4b like/unlike comparisons referenced to those first donors differ at position $i$ exactly when $d_i\ne d_1$. A mixed disagreement therefore separates the chains under Rule 4b and gives a tagged fork an uppercase R/S descriptor. Complete disagreement leaves all like/unlike pairs matched, and Rule 5 distinguishes the opposite first hands, giving lowercase r/s. Complete agreement gives two interchangeable ligands and no stereogenic unit at the fork. The H and ring ligands at the fork occupy two other distinct constitutional ranks. A redundant raw fork tag on identical twigs has no effect.

The outer comparison uses Rule 4a. Its order is chiral stereogenic, then pseudoasymmetric, then nonstereogenic. The right fork is always pseudoasymmetric. The left fork therefore loses for equal words and wins for mixed disagreement. In the complementary case with matched frames, the full configured branches exchange and tie under every subsequent rule. This is a certified equal priority, a different result from insufficient input to the reader. [IUPAC P-92.5, including the Rule 4a worked example](https://iupac.qmul.ac.uk/BlueBook/P9.html#9205) · [IUPAC Rule 5](https://iupac.qmul.ac.uk/BlueBook/P9.html#9206) · [Mata and Lobo on diastereomorphic and enantiomorphic ligands](https://doi.org/10.1016/j.tetasy.2005.05.037)

## Two always-assigned E/Z comparisons

Keep the near-ring frames matched. Set the two fork frames oppositely and calibrate them once with the known pair $u,\bar u$. In that complementary control all earlier comparisons, including those involving strict uppercase hands, tie. Rule 4c favours r over s. Reversing both fork frames interchanges the fork letters, so either of the following settings is available. The settings are then held fixed as $v$ varies.

| Configuration of left and right forks on the complementary control | $v=u$ | $v=\bar u$ | All other $v$ |
| --- | --- | --- | --- |
| r, s | E | Z | Z |
| s, r | E | E | Z |

The first setting tests **exact identity**. The second tests **identity up to a mirror of the attached chain**. Changing the fork frames leaves both strict Rule 4a outcomes alone and changes the answer only for the complementary word. In the generator’s neighbour order, the left fork uses the clockwise tag for r on the complementary control exactly when the first reference bit, taken as a Boolean, differs from the condition “zero spacer and two or more donors”. This follows by comparing the first donor’s inward and outward carbons. With zero spacer its inward fork outranks an outward CH₂ leading to another donor, while an outward CH₂Cl outranks the fork. With at least one spacer the outward route wins in both cases. At the fork the two twig carriers move together past the ring carrier when spacers are introduced, preserving the parity of that part of the permutation. The calibration depends on the reference word and the carrier frame. It can be completed before choosing the test word. The alkene descriptor is ordinary E or Z in both settings. [IUPAC P-92.5.3, Rule 4c](https://iupac.qmul.ac.uk/BlueBook/P9.html#920503)

A four-input parity control uses a different wiring of the words. With two CH(F) sites per chain, put $(u,v)$ on the left and $(u,v\oplus01)$ on the right. Exactly one fork then has a single mismatch and hence two diastereomorphic twig ligands. At the specified cis carrier pairing an odd total number of one bits in $u,v$ gives Z, an even total gives E. All 16 inputs are strict Rule 4a comparisons. This parity identity is for the two-position construction.

## What a ligand summary would have to retain

For any two different $m$-bit configurations of one test chain, a fixed chemical context distinguishes them. Choose the first word as the reference $u$ in the exact-identity setting, then exchange only the single test twig. The outputs differ. Thus any context-independent summary of these rooted configurations that suffices for exact prediction in every such context needs **at least $2^m$ distinct states**. A fixed-width binary summary needs at least $m$ bits even for this single constitution at each length.

With access only to the matched-frame three-outcome protocol, each query selects one of the $2^{m-1}$ pairs $\{u,\bar u\}$. E or absence identifies the member. Z rules out that pair and no others. In the worst case $2^{m-1}$ queries are necessary and sufficient to recover an unknown word, including with adaptive choice. Even after excluding all but one pair its two members still need to be distinguished. These are observations across specified graph constructions, without a proposed laboratory measurement.

## Scope and replay

The public reader classifies saturated carbon twig pairs using canonical rooted encodings of configuration and of the mirrored configuration. It requires the other two ligands at an admitted fork to be constitutionally distinct from each other and from the twins, and it verifies strict constitutional priorities at the ordinary donor occurrences. It compares the resulting unit kinds on the full retained ring arms. It can also certify a configured arm exchange, or use Rule 4c when erasing only the pseudo-fork tags certifies the earlier ties and the necessary occurrence order is unique in the supported certificate. The successor study admits nested stereogenic twin forks with occurrence-level comparison evidence. Arbitrary multiple-reference classes remain open. [Nested-fork results](nested-fork-activation.md). [Reader](../../tools/exocyclic_ring_priority.py)

The multi-rule panel contains 2,761 bond frames. It exhausts unequal-class comparisons through three donors per twig and the matched-frame three-outcome experiment through four donors. Long controls include a last-hand inversion with 32 donors per chain and 12 methylenes before its first donor. The 240 Rule 4c controls compare the two fork letters and the bond. RDKit 2025.09.6 and stock Centres 1.0 share implementation history. Their molecular outputs and the all-length proof provide distinct checks. [Molecular construction and tests](../../validation/ring-chronology/check_twin_fork_order.py) · [Stock Centres source revision](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804)

A separate panel holds the entered fork tags fixed even when a tag is redundant on identical twigs. In 1,376 calibrated readings, 124 complementary inputs use Rule 4c and the other 1,252 use Rule 4a, always in sphere two. [Fixed-frame predicate tests](../../validation/ring-chronology/check_twin_fork_predicates.py)

A branched-twig panel replaces the straight chain with a tagged CH bearing two different daughters, CH(F)Cl and CH(Br)I. Swapping the order in which their bonds were entered and compensating the local tetrahedral tag preserved the canonical isomeric SMILES and assigned descriptors. The 640 bond readings included 512 Rule 4a decisions, 64 Rule 4c decisions and 64 certified ties. The stock replay also queries 1,152 assigned fork letters on these structures. [Branched-twig controls](../../validation/ring-chronology/check_branched_twin_forks.py)

Use Python 3.11 with RDKit 2025.09.6, and Java 17 with CP set to the compiled pinned stock Centres core and Guava 13.0.

```sh
mkdir -p tmp/classes
python3 validation/ring-chronology/check_twin_fork_order.py --export-centres tmp/twins.tsv
python3 validation/ring-chronology/check_twin_fork_predicates.py --export-centres tmp/fixed-frames.tsv
python3 validation/ring-chronology/check_branched_twin_forks.py --export-centres tmp/branched.tsv
javac --release 17 -cp "$CP" -d tmp/classes validation/ring-chronology/{CentresProbe,MixedRingOrderOracle}.java
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/twins.tsv
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/fixed-frames.tsv
java -cp "tmp/classes:$CP" MixedRingOrderOracle < tmp/branched.tsv
```
