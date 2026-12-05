# A fractional duplicate at the opposite alkene carbon

In a ring-cis cycloalkene bearing B(OH)₂ at one alkene carbon, the other carbon can have two ligands that tie all the way to the opposite alkene carbon. One ligand follows the ring. The other follows a methylene chain to an odd carbon ring with one mobile vacancy. Choosing the chain length puts the opposite alkene carbon and the pendant ring's attachment carbon in the same sphere.

With a fresh root at the substituted end, the next row on the ring arm is **[6, 6, 5]**. The two sixes are a ring-closure copy and a multiple-bond copy of the starting carbon. The five is the real boron. At the same three digraph addresses the pendant presents **[6, 6, 6(n−1)/n]**, where *n* is its ring size. The ring arm wins exactly when *n* < 6. Entry from the opposite alkene carbon makes that carbon terminal on return. The pendant then wins for every size. At the far endpoint the ring carbon outranks boron on the first sphere under either history.

| Pendant ring size | Duplicate | Fresh/fresh, ring-cis | Entered/entered, ring-cis | Shared by all four readings |
| ---: | ---: | --- | --- | --- |
| 3 | 4 | Z | E | No |
| 5 | 24/5 | Z | E | No |
| 7 | 36/7 | E | E | Yes, E |
| 9 | 16/3 | E | E | Yes, E |

Lean proves the threshold for every odd *n*, any number of earlier tied spheres and any later rows. The molecular theorems apply when the computed arm tables have the stated frontier or terminal prefix. The replay verifies those frontier shapes on graphs with main rings of size 8, 10 and 12. It also tests all vacancy positions, reversed bond lists and bond directions, and cis/trans coordinate frames. Across 144 graphs and 288 frames, the first difference occurs in sphere VIII, X or XII. The Blue Book gives the five-membered duplicate explicitly. The other sizes in the table use the same uniform single-vacancy model. The constructed coordinates specify the local alkene frame. [Threshold and molecular theorems](../../EndocyclicVacancyThreshold.lean) · [Molecular replay](../../EndocyclicVacancyReplay.lean) · [Blue Book P-92.1.4.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.1.4.4)

### Saved molecules and cancellation at both ends

The public raw reader returns all four strict Rule 1a readings in a common geometric frame. It requires explicit ligands, a decision at both ends under each history, and a target double bond outside the localized mancude edge set. Moving the five-membered pendant's vacancy changes a written double bond to single. Its own measured cis frame therefore receives no fixed-axis report. The mixed fields use the smaller atom index as the fresh end first, then the larger. The companion reader returns a descriptor exactly when all four readings agree. A preferred-name decision also depends on the applicable naming policy. [Readers and exact criterion](../../../../TetraStereo/Engine/RingMancudePositions.lean)

| Saved ring geometry | Fresh/fresh | Entered/entered | Fresh/entered | Entered/fresh |
| --- | --- | --- | --- | --- |
| Cis 1-octylcyclooctene | Z | E | E | Z |
| Cis 1-decylcyclodecene | Z | E | E | Z |
| Cis didecyl fixture | Z | Z | E | E |
| Trans didecyl fixture | E | E | Z | Z |

independent review proposed ring-cis 1,2-dipentylcyclohexene as a control. Both ends change their winning ligand in sphere VI. The two changes cancel in the symmetric readings, which both give Z. The mixed readings both give E. The saved octyl and decyl structures continue to discriminate between the root conventions. The source basis for choosing one on an exterior return remains open. [Archived inputs](cases.jsonl) · [Comparison with the published digraph](../cyclic-alkene-configuration/source-adjudication.md)
