# Moving one carbon-13 by one bond switches the alkene descriptor in a cross-linked cage

On one computed geometry of a C₂₂H₃₆ hydrocarbon, placing the sole ¹³C at three consecutive methylenes gives **Z, E, Z**. All 58 atomic coordinates are identical in the three assignments. In the equal polymethylene bridges of Marshall and Lewellyn’s [10.10] system, a single ¹³C anywhere on either bridge makes that bridge senior at both ends. The difference can be traced to two added C–C bonds. [Marshall and Lewellyn (1977), footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) · [Equal-bridge isotope result](betweenanene-isotope-patterns.md) · [Computed conformer](data/crosslinked-alkene/a4-conformer.sdf)

## A molecular example

Call the alkene carbons *p* and *q*. Join them by the double bond and by two carbon chains A1…A10 and B1…B10, both numbered from *p*. Add the single bonds **A2–B6** and **B2–A6**. Exchanging every A with its corresponding B preserves the constitution and fixes both alkene carbons. Consequently each end has two ligands of equal constitutional priority before isotope mass is considered.

![Exterior paths from p to q with cross-links A2–B6 and B2–A6 and site A4 circled](data/crosslinked-alkene/exterior-graph.svg)

*Exterior paths only. The p=q bond is omitted for clarity. The two cross-links pass each other without sharing an atom.*

| Site of the sole ¹³C | Bonds to label from *p*, via A1 / B1 | Bonds from *q*, via A10 / B10 | Senior at *p*, *q* | Descriptor on deposited coordinates |
| --- | --- | --- | --- | --- |
| A3 | 3 / 6 | 8 / 7 | A, B | Z |
| A4 | 4 / 5 | 7 / 8 | A, A | E |
| A5 | 5 / 4 | 6 / 9 | B, A | Z |

For A3, the shortest route from *q* through B10 reaches B6, crosses to A2 and continues one bond to the label. At A4, proceeding from *q* directly along A becomes shorter. The analogous change at the other end occurs at A5. Every comparison in the table is strict. Until the first real occurrence of the marked carbon, the two ligands have matching isotope observations. At the deciding sphere, the heavier carbon raises the priority of the ligand that reaches it first. The A attachments project to opposite sides on this conformer. [IUPAC Sequence Rule 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203) · [IUPAC alkene descriptor assignment](https://iupac.qmul.ac.uk/BlueBook/P9.html#920401)

## When a single label is protected

Remove *p* and *q*. Suppose this leaves two separate, isomorphic connected carbon skeletons, each attached once to each end, and the isomorphism matches the attachment atoms. Branching and internal rings are allowed. Place one heavier carbon isotope at *x* in the first component. Write *a* and *b* for its attachments on the *p* and *q* sides and *D* for their shortest distance inside the component.

From *p*, the first component reaches the mark in **1 + d(a,x)** bonds. Starting instead through the second component requires traversing it to *q*, entering the first component at *b*, then reaching *x*. Its shortest such path has **3 + D + d(b,x)** bonds. By the triangle inequality, the second route is at least two bonds longer. If *q* is excluded from that search, the second component cannot reach the mark at all. The same proof from *q* gives the same winning component. The lower bound of two is attained when the label is at the far attachment. For the fresh endpoint trees, the two losing margins sum to **4 + 2D**, independent of label position.

This argument uses the symmetry of the unlabelled constitution so that earlier sequence rules tie. A single heavy isotope is essential to the first-arrival argument. Each shortest path is simple, hence reaches a real atom before any duplicate of that occurrence can decide the comparison. As a molecular control, we replaced the crossed bonds by an internal five-membered ring and a methyl branch on each chain. All 22 possible single-label positions gave the same prediction in both alkene frames. [Control and replay](../../validation/ring-chronology/check_crosslinked_isotopes.py)

## Which sites switch in the cross-linked family?

Take equal chains of length *n*. Cross-link Aᵢ to Bⱼ and Bᵢ to Aⱼ for an **even** separation *m = j − i ≥ 2*. Put the label at Aₛ and let *k = (i+j)/2*. The winning carriers are **A, B** for *s < k*, **A, A** for *s = k*, and **B, A** for *s > k*. Exchanging A and B gives the result for a label on B. Thus precisely two of the 2*n* single-label placements select the same original chain at both ends.

**Proof.** Within the crossed span write *t = s − i*. From the left, after subtracting the common access distance, the two routes cost *t* and *1 + m − t*. From the right the costs are *m − t* and *1 + t*. These are the two directions around the cycle formed by the crossed bonds and the intervening chain segments. For even *m*, each comparison is strict. Both ends select A exactly at *t = m/2*. On the left tail, the near end reaches the label directly. The far end reaches the same tail through the cross-link of length one before it could traverse the span of length *m*. Interchanging the ends proves the right-tail case.

A path through the opposite alkene carbon cannot give the **first** arrival across the two carriers. By the A/B symmetry, the route to that carbon can approach via the same port it would next leave. Removing the two-edge backtrack gives a shorter exterior walk to the label, and deleting any loops only shortens it further. Such paths can shorten the losing route. The proof uses them only to bound the earliest arrival. The table above gives instances where both endpoint-history choices yield the displayed distances.

## Verification and scope

- Lean kernel-checked the midpoint and off-midpoint inequalities for arbitrary even span. A separate evaluation of the repository’s molecular comparator reproduced the three rows, under both fresh and partner-entered histories. Without the cross-links all three sites selected A at both ends. The molecular evaluation uses the six carrier coordinates from the deposited file. The reduction from arbitrary molecular paths to the inequalities is the hand proof above. [Lean theorems and molecular replay](../../validation/ring-chronology/CrosslinkedBridgeIsotope.lean)
- RDKit 2025.09.6 agreed on **12,840 labelled alkene frames** across **240** carbon graphs with chain lengths 8–16 and shortest alkene-containing ring at least eight. All forty label/frame combinations on the displayed graph also reproduced when the C=C bond record was created in the opposite order and all atoms were renumbered in reverse. The two frames per graph are supplied stereo inputs. [Executable sweep](../../validation/ring-chronology/check_crosslinked_isotopes.py)
- For the three adjacent-site examples we embedded the A4-labelled graph with ETKDGv3 (seed 1977), optimized a conformer with MMFF, and saved all 58 coordinates. The replay clears stereo tags, moves the isotope, and perceives stereochemistry anew from the identical coordinates. The C=C distance is 1.339 Å and the cosine between the two projected A attachment directions is −0.765. The four junction configurations are thereby retained. On this fully specified conformer RDKit also reports *E* with no ¹³C. The constitutional comparison of the unmarked graph ties, leaving later stereochemical rules available. The three labelled cases already resolve by isotope mass. Synthesis and experimental geometry of this cage have not been established here. [Coordinate file](data/crosslinked-alkene/a4-conformer.sdf) · [3D reassignment](../../validation/ring-chronology/check_crosslinked_isotopes.py)

An independent AI-assisted review derived the single-label protection for tree-shaped bridges and reviewed the cyclic-component distance bound and crossed-span argument. The review’s observation about paths through the opposite carbon sharpened the distinction between predicting the winner and predicting the losing distance. The numerical evidence above comes from the repository replays. Historical priority for the cross-linked family has not been investigated.
