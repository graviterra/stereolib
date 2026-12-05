# When a carbon branch changes endocyclic alkene priority

At the substituted endpoint of a simple endocyclic monoalkene, a branched saturated alkyl pendant outranks the ring under fresh endpoint rooting **exactly when its first branch carbon is reached at or before the opposite alkene carbon**. The opposite carbon bears H. The path through the ring consists of methylenes up to that carbon. The pendant can have arbitrary additional branching.

Let R be the ring size and B the sphere of the first pendant carbon with two or three forward carbon neighbours. Both the ring attachment and the pendant attachment are in sphere I. The opposite alkene carbon is in sphere R − 1.

| First pendant branch | Senior arm | First unequal sphere |
|---|---|---|
| B < R − 1 | Pendant | B + 1 |
| B = R − 1, methine (CH) | Pendant | R + 1 |
| B = R − 1, quaternary carbon | Pendant | R |
| B > R − 1 | Ring | R |
| Straight pendant of L carbons | Ring | min(R, L + 1) |

The surprising case is the methine exactly opposite the return. Both paths then present (C,C,H) in sphere R. The two carbons exposed by the ring are terminal copies of the starting alkene carbon. Each of the pendant's two real carbons bears three forward H or C atoms. This makes the pendant senior in sphere R + 1 even when each real carbon is itself quaternary. All subsequent branching leaves that order intact. A quaternary carbon at the first fork already presents (C,C,C) in sphere R.

For example, on a cyclooctene with six pendant methylenes before the first fork, a methine wins at sphere IX and a quaternary carbon wins at VIII. With seven methylenes before the first fork, the ring wins at VIII in both cases. The H-bearing alkene end ranks its ring carbon first. Consequently a ring-cis face receives E when the pendant wins and Z when the ring wins under this convention. Transposing the measured face reverses the assignment.

## What Lean checks

The classification takes a rooted, hydrogen-complete saturated carbon occurrence tree, with its three forward valences in arbitrary order at each carbon. Every such tree either ends in a methyl after a methylene segment or reaches a first methine or quaternary carbon. The comparison theorem includes exact equality at all earlier horizons. The molecular theorem relates this classification to both successfully constructed production keys on the actual expanded graph, at every depth within the reader's budget. Its inputs identify a simple written ring, an ordinary admitted expanded graph, and a live pendant occurrence with the alkyl-tree structure. A separate local theorem needs only the walk to the fork and up to three rows there, with a sufficient reader budget. [Tree classification and molecular theorem](../../EndocyclicAlkylTree.lean) · [Local fork theorem](../../EndocyclicAlkylBranch.lean)

## Molecular replay

The 364 parameterized cases span ring sizes 3, 4, 6, 8, 10 and 12. They include both fork types and every ordered pair of 0–3 forward carbon neighbours on the first two children at a coincident fork. Swapping two equivalent branch drawings can represent the same constitution. The Lean replay checks all prefixes through one sphere past the predicted first difference, the full Rule 1a keys, and the public endpoint-rooted reading on synthetic coordinates. For a triangle the same ring atom neighbours both endpoints. Exchanging its position invalidates the four-side measurement in all 44 triangle controls. The other 320 cases give opposite descriptors after exchanging the far ligand positions. These are coordinate controls for the reader. [Lean molecular replay](../../EndocyclicAlkylBranchSweep.lean)

The three previously saved branched fixtures also realize the coincident methine. The eight- and ten-membered rings tie through spheres VIII and X, and their cis coordinates give E. The twelve-membered ring ties through XII, and its trans coordinates give Z. The replay locates the two actual methyl children and verifies the result on the original atom numbering and coordinates. Saved structures and results (private checkpoint; not distributed)

Centres 1.0 independently rebuilds the explicit-hydrogen graphs, permutes heavy-atom IDs, varies the direction of written heavy bonds, shuffles the bond list and compares the actual root edges using Rule 1a. Its winner agrees with Lean in all 364 cases. Centres checks the full ranking. The first differing sphere and the geometry controls were checked in Lean. Outputs, sources and replay instructions (private checkpoint; not distributed)

The hypothesis of fresh endpoint rooting matters on reaching the opposite carbon. Blue Book P-92.1.4.2 and P-92.1.4.3 specify multiple-bond duplication and opening of cyclic ligands. The source audit still leaves the choice of initial history open on an exterior return through this two-atom core. [IUPAC Blue Book](https://iupac.qmul.ac.uk/BlueBook/P9.html) · [Digraph source audit](../cyclic-alkene-configuration/source-adjudication.md)
