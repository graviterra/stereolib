# Priority when both alkene ends carry alkyl groups

In a simple endocyclic alkene with a methylene ring path and saturated alkyl groups at both ends, the two pendant trees can branch independently. Under fresh endpoint rooting the comparison at either end needs the first non-methylene carbon of the near pendant and at most one shell of the alkyl group on the opposite carbon. The latter shell can reverse E/Z even when the measured ring face stays fixed.

Let R be the ring size and B the sphere of the first near pendant carbon that is a methyl, methine or quaternary carbon. The intervening pendant carbons are methylenes. The first ligand atom is in sphere I. The long path round the ring reaches the opposite alkene carbon in sphere R − 1.

| Near pendant at B | Position | Senior arm | First unequal sphere |
|---|---|---|---|
| Methyl | B < R − 1 | Ring | B + 1 |
| Methine or quaternary carbon | B < R − 1 | Pendant | B + 1 |
| Any | B > R − 1 | Ring | R |
| Methyl or methine | B = R − 1 | Ring | R |
| Quaternary carbon | B = R − 1 | Compare the child groups below | R + 1 |

In the last row, both arms present (C,C,C) in sphere R. The ring has one real carbon from the far alkyl group and two terminal copies of the starting carbon from ring closure and the double bond. The near pendant has three real carbon children. Count the forward carbon neighbours of each real child, excluding its incoming bond. **The ring wins if its real child has more forward carbons than every one of the three pendant children.** If it ties the strongest pendant child, the pendant wins on the next child group within the same sphere. For example, a ring child with three forward carbons outranks pendant children with two each, even though the pendant contributes six forward carbons altogether.

On either end, for every admissible pair of such classified paths, the comparison supplies the sign of the full production keys. Apply it at each endpoint. A measured ring-cis face gives Z when both comparisons choose the same kind of arm and E when they differ. The trans face reverses this assignment. The geometry theorem includes missing measurements and ties at the available horizon. [All-depth comparison](../../EndocyclicDialkylOrder.lean) · [Return-fork derivation](../../EndocyclicOppositeAlkyl.lean) · [Both production keys and the geometry reader](../../EndocyclicDialkylFace.lean)

## Keeping the coordinates fixed

A 20-carbon cyclooctene test pair changes the last heavy bond from 15–19 to 18–19. Atom 19 is a terminal methyl in each graph. Lean checks that all preceding heavy bonds coincide, and hydrogen expansion gives the same 58 indexed atom specifications. The ring and all four exterior ligand IDs used to measure the face remain the same. With the methyl on atom 15, the near pendant wins and the far ring wins. Moving the attachment to 18 exchanges one forward carbon between the competing child groups, and the ring wins at both ends. The near arms tie through sphere VIII in both graphs. [Molecular replay](../../EndocyclicMethylMove.lean)

## Scope and evidence

The formal molecular hypotheses include an admitted ordinary expanded graph, a supported ordered cyclic frame, live occurrences for the two arms and methylene paths to their returning carbons. Each near pendant has a hydrogen-complete saturated alkyl tree. The opposite end's local observation follows from a real valence-four return, the written double and single bonds, and the saturated real exterior child. The proofs do not require the deeper exterior trees to be straight, identical or canonically numbered.

The controlled series contains all 256 ordered child-degree environments on an eight-membered ring and 128 cases on other ring sizes. Centres 1.0 independently builds the valence-complete graphs under shuffled atom numbering, heavy- and light-bond orientation, and edge order. It checks both endpoint orders from fresh roots. The Lean replay additionally checks the tied prefixes, first difference and both synthetic face readings. Results and verification (private checkpoint; not distributed)

These results use the independently rooted endpoint construction. IUPAC describes how to open cyclic ligands and represent multiple bonds. The existing source audit leaves the choice of initial history at an exterior return through a multiatom core open. [Blue Book P-92](https://iupac.qmul.ac.uk/BlueBook/P9.html) · [Primary-source audit](../cyclic-alkene-configuration/source-adjudication.md)

The fixed-seed series independently grows a saturated pendant at each end of 96 rings, with up to 55 carbons per graph. All 192 end comparisons agreed on the first unequal sphere and full sign, including all nine combinations of methyl, methine or quaternary tip before, at or beyond the return. All 96 cis controls and all 96 trans controls gave the predicted descriptors. In the single-bond migration above, the previously agreeing constructions separate on the second graph and the preferred reader abstains on both faces. Random graph results (private checkpoint; not distributed) · Single-bond migration (private checkpoint; not distributed)
