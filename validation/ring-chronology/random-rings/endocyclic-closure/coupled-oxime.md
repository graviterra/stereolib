# Two individual descriptors in a cyclic oxime

The IUPAC drawing assigns **(1seqCis,4R)-N-hydroxy-4-methylcyclohexan-1-imine**. Its two ring paths tie under constitutional comparison. Rooting at C1 gives two occurrences of C4, with the upper arm carrying the R auxiliary descriptor. That arm lies beside OH, giving seqCis by Rule 5. Rooting at C4 gives two occurrences of C=N. The upper arm carries the cis auxiliary descriptor and ranks first by Rule 3, giving R for the drawn wedge. Each calculation uses the molecular graph and the local orientations. Neither needs the other's final descriptor as an input. [IUPAC Blue Book P-93.5.1.4.2.2, example 1](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-93.5.1.4.2.2) · [Structure](https://iupac.qmul.ac.uk/BlueBook/P9gif/P93514q.gif) · [C1 root](https://iupac.qmul.ac.uk/BlueBook/P9gif/P93514r.gif) · [C4 root](https://iupac.qmul.ac.uk/BlueBook/P9gif/P93514s.gif)

| Pendant at C4 | Imine | C4 | Reflected imine | Reflected C4 |
| --- | --- | --- | --- | --- |
| Methyl (source drawing) | seqCis | R | seqTrans | S |
| Ethyl | seqCis | R | seqTrans | S |
| n-Propyl | seqTrans | R | seqCis | S |
| Isopropyl | seqCis | R | seqTrans | S |

The last three rows are predictions with the same local geometry. The two propyl isomers have the same formula. With n-propyl, two methylenes lead to a terminal methyl. At the deciding sphere its hydrogens outrank the phantom children of the return duplicate, while nitrogen on the real imine side outranks hydrogen. Isopropyl branches immediately. Its two carbon children put it ahead of both ring directions at the earlier sphere. Passing one direction changes the auxiliary hand relative to the order at C4. Passing both preserves that relationship.

## What Lean proves

Let each ring arm have **k** methylenes between C1 and the opposite substituted CH. Let **t** count successive pendant methylenes before the first methyl, methine or quaternary carbon. Each shared methylene contributes the sorted row [6,1,1]. The duplicate return contributes [0,0,0] and the real imine direction starts its deciding row with 7. For every saturated alkyl tree represented by the recognizer, the pendant outranks exactly one of those two profiles if and only if **t ≥ k**. The conclusion holds for arbitrary continuations after the deciding sphere. In a straight chain this means at least half as many pendant carbons as atoms in the ring. [Profile and parity proofs](../../CyclicOximeLaw.lean)

The parity proofs take the four ray orders as hypotheses and establish the relation between the two descriptors for every coordinate frame on which the hand and face measurements succeed. The molecular reader computes those orders from input bonds, checks constitutional ties and checks agreement of the auxiliary orders under both target π-copy treatments. The replay compares each computed order with the predicted one before checking the descriptors. A proof deriving all four orders from every accepted raw graph remains open. [Reader](../../../../TetraStereo/Engine/RingCyclicOxime.lean) · [Molecular replay](../../CyclicOximePair.lean)

The replay covers 25 straight-chain constitutions on four- through twelve-membered even rings, each in two bond-record orders, and 36 branched constitutions on four- through ten-membered even rings. Eight local frames per input vary OH placement, the tetrahedral wedge and reflection. The inputs also check refusal on a collinear OH or a planar tetrahedron. These are local stereochemical readouts of supplied coordinates. Only the methyl example has the source assignment shown above.
