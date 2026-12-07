# One isotope-labelled constitution, two alkene configurations

Two methylene carbons in a model C₂₄H₄₀ cage are interchangeable in its constitutional graph. Replacing the first with ¹³C gives **E**. Replacing the second gives **Z**, with all 64 atomic coordinates held fixed. Erasing stereochemistry gives the same isotope-labelled molecular graph in both cases. The substitutions therefore distinguish **diastereotopic sites** on the specified cage geometry. In our previous example the sites had different positions in the constitutional graph. Here connectivity alone, even with the isotope retained, cannot distinguish the products. [Coordinate file](data/crosslinked-alkene/balanced.sdf) · [IUPAC definition of diastereotopic](https://goldbook.iupac.org/terms/view/D01685) · [Previous cross-linked example](crosslinked-alkene-single-isotope.md)

![Two positions adjacent to L0 on the four-arc cycle, marked E and Z for the deposited geometry](data/crosslinked-alkene/balanced-sites.svg)

*Each dot is a carbon. The diagram shows only the exterior cycle. The alkene carbon p connects to L₀ and L₁ through equal three-bond paths. The other alkene carbon q connects to R₀ and R₁ through equal four-bond paths. The letters describe the deposited 3D geometry.*

## Why equivalent sites give different products

Every L junction connects to both R junctions. In the depicted molecule all four connecting arcs are three bonds long. Exchanging R₀ with R₁, the associated tails and their arcs preserves the molecular graph, fixes both L junctions and maps the two marked positions into each other. The individual substitution at either site selects L₀ at the left alkene carbon. At the right it selects the R junction belonging to the marked arc. Those two attachments lie on opposite sides at the right end, so the assignment switches. Each product has one ¹³C and 23 other carbons.

We generated a conformer of the unlabelled cage with RDKit ETKDGv3 (random-coordinate start, seed 1980) and optimized it with MMFF. For each substitution the replay clears all stereo tags and perceives them anew from the same coordinates. The two canonical SMILES with stereochemistry removed and isotopes retained agree exactly. The stereochemical SMILES differ, and the double bond reads E versus Z. The junction descriptors at L₀, L₁, R₀ and R₁ are S,S,S,S in the first product and R,R,S,S in the second. Isotope substitution can also change those priority assignments with the coordinates fixed. As a mirror control, reflecting every x coordinate leaves the assignments unchanged: labelling SDF atom **17** gives **E**, and labelling SDF atom **19** gives **Z**, with atom numbers counted from one. The [coordinate replay](../../validation/ring-chronology/check_crosslinked_span_widths.py) constructs this reflection directly from the deposited SDF. This is a substitution test on a computed structure. Experimental isolation and configurational lifetimes are open. [Coordinate and canonicalization replay](../../validation/ring-chronology/check_crosslinked_span_widths.py)

## A rule for all four arcs

Let L₀–R₀ and L₁–R₁ have length *m* bonds and the two opposite-index arcs have length *c*. All arcs and tails are unbranched saturated carbon paths, internally disjoint. The two tails at a given end have equal positive length. The C=C is the only multiple bond. The result is for one exterior ¹³C, with uniform isotope background and no other stereochemical inputs needed for a strict constitutional or isotope ranking. For a tie at this stage, additional independently specified stereo can require later CIP rules.

For **unequal widths** write *u* for the longer arc length and *v* for the shorter. There are two possible ways to pair left and right attachments, along the short arcs or along the long arcs. Selecting one pairing or the other gives opposite letters on a fixed frame.

| Position of the single ¹³C | Pairing of the senior attachments |
| --- | --- |
| On a tail, at a junction, or inside either short arc | Short-arc pairing |
| Inside a long arc, *t* bonds from its left junction | Long-arc pairing precisely when **∣2t − u∣ < v** |
| At either boundary, *∣2t − u∣ = v* | Short-arc pairing |

**Derivation.** Exchanging both left junctions and both right junctions preserves the unlabelled graph, so earlier constitutional comparisons between the two carriers at each alkene end tie. For a mark on a long arc, the two exterior distances from the left junctions are *t* and *v + u − t*. From the right they are *u − t* and *v + t*. Equal access tails add the same constant. A route through the far alkene carbon cannot produce the first arrival across the competing carriers. By the exchange symmetry, there is an equally short approach to that carbon via the port the route would next leave. Removing the resulting backtrack gives a shorter exterior walk. These formulas compare exterior routes: a path through the opposite alkene carbon can shorten a losing route. They establish which carrier arrives first, rather than every shortest distance in a fresh endpoint tree.

**The equal-distance decision is chemical.** At a boundary, each ligand contains a real occurrence of the *same* ¹³C in the first marked sphere. CIP compares that sphere in the branch order established by the preceding rules. At the entry junction one outgoing direction reaches the next junction after *v* bonds. Its carbon has forward atomic-number list **[C,C,H]** while the corresponding carbon *v* bonds along the longer direction is still a methylene with **[C,H,H]**. Rule 1a therefore ranks the short direction first. Of the two tied arrivals, only the route starting along the short direction places ¹³C in that senior branch. Rule 2 decides in its favour. For a short-arc interior site both own attachments reach it strictly first. For a tail or junction the near end selects its own tail and the far end enters by the short arc. [IUPAC Blue Book, ranking beyond sphere II](https://iupac.qmul.ac.uk/BlueBook/P9.html#9202010103) · [Sequence Rule 2](https://iupac.qmul.ac.uk/BlueBook/P9.html#9203)

For **equal widths**, either arc's interior selects that arc's own endpoints by strict distance. At a junction or on a tail the far end ties under constitutional and isotope ranking. Exchanging just its two ports fixes the marked site. This independent exchange is also the symmetry behind the pictured pair of products.

## How many labels are needed?

The open interval *(u−v)/2 < t < (u+v)/2* contains *v* integer sites per long arc when the lengths have opposite parity, and *v−1* when they have the same parity. **When the short arc is one bond and the long arc has odd length, the long-arc pairing is impossible with one label anywhere.** Two suffice: label the two immediate alkene attachments belonging to one desired pair. Each end then resolves at sphere I. With a one-bond short arc and an even long arc, a single label at the midpoint suffices.

In a balanced cage with all arcs one bond long there are no interior arc sites. No single exterior label breaks both end ties, and the same two-label construction works. At any larger balanced width one label can select either pairing. These minimum counts concern assignment by isotope substitution on the specified uniform starting graph. [Kernel-checked interval and existence results](../../validation/ring-chronology/CrosslinkedSpanWidth.lean)

For a held-out **11/3** long/short-arc case, the two boundaries are *t* = 4 and 7. When the chosen long arc's attachments are cis, labels at **t = 4, 5, 6, 7** are predicted to give **E, Z, Z, E**, respectively. The boundary sites select the short-arc pairing; the two interior sites select the long-arc pairing. This is a prediction from the rule, outside the 1–8 width sweep reported below.

## Checks

An independent AI-assisted review derived the branch-order decision and flagged that first-arrival distances alone cannot justify the minimum isotope count. The ordered [C,C,H] versus [C,H,H] comparison supplies that missing step. Lean kernel-checked the interval and the condition for it to contain a site for arbitrary unequal positive widths. The reduction from the molecular graph to those inequalities is the hand proof above. The repository's molecular comparator separately reproduced ten diagnostic cases, including two equal-distance boundaries, a balanced-cage residual tie and a two-label rescue, under both fresh and partner-entered histories. [Lean theorems and molecular evaluations](../../validation/ring-chronology/CrosslinkedSpanWidth.lean)

RDKit 2025.09.6 matched the predicted outcomes for **14,080 single-label frames**, including **768 equal-distance boundary frames**, over 256 ordered choices of lengths and access tails. It also matched **1,024 two-label controls**. The sweep uses explicit local frames. The 64-atom example above independently reperceives the frame from coordinates. These counts are test inputs and include symmetry-related presentations. [Reproducible sweep](../../validation/ring-chronology/check_crosslinked_span_widths.py)

### Reproduce the prediction

From the repository root, run the following command with RDKit 2025.09.6 installed in the active Python environment.

```sh
python3 validation/ring-chronology/check_crosslinked_span_widths.py
```

The replay reads the deposited coordinates for the 64-atom cage. It also checks the reflected coordinates, both specified alkene frames for the 11/3 case, and the original width sweep.
