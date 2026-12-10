# A complete R/S assignment can describe both achiral and chiral ring configurations

Suppose the connectivity is known and every ring carbon carries an uppercase R or S descriptor. Can one decide whether the molecule is superimposable on its mirror image? Even for a saturated carbon ring bearing one chlorine and one hydrogen at every carbon, the answer is no. At eight carbons, the same assignment describes an achiral configuration and both members of an enantiomeric pair. The number of examples for one assignment grows exponentially with ring size.

The underlying caution has a clear precedent. John Mayfield, Daniel Lowe and Roger Sayle illustrated the ambiguity with two octamethylcyclooctanes on [slide 27 of their 2017 ACS presentation](https://www.nextmovesoftware.com/talks/Mayfield_ChanIngoldPrelog_ACS_201708.pdf#page=27). Here we count the achiral configurations and mirror pairs in an explicit family, extending the [ring descriptor collision construction](complete-ring-descriptor-collisions.md).

## The eight-carbon example

Number the ring consecutively. At each carbon, a bit records local tetrahedral parity in the order (previous carbon, next carbon, chlorine, hydrogen), with 1 for clockwise. The table uses the same locant order for bits and descriptors.

| Local parities | Descriptors in order | Mirror relationship |
| --- | --- | --- |
| `00001111` | `SRSRRSRS` | Achiral |
| `00010111` | `SRSRRSRS` | Enantiomer of the next entry |
| `10001110` | `SRSRRSRS` | Enantiomer of the preceding entry |

A rotation shifts the bit word. Reversing the numbering reverses the word and complements each bit because it exchanges the first two ligands. Reflection in space complements every bit with the numbering held fixed. Consequently plain reversal also represents the mirror, up to renumbering. The first row is a rotation of its reversal. For the other two, plain reversal interchanges their classes, while neither a rotation nor a complemented reversal identifies them. Their ordinary descriptors agree because ligand priorities depend on the other ring carbons.

## Exponentially many configurations with one assignment

For each integer $m ≥ 1$, a ring with $48m$ carbons admits one indexed descriptor assignment shared by **at least $4^m$ distinct configurations**. Within the constructed set, exactly $2^m$ are achiral. The rest form $(4^m-2^m)/2$ enantiomeric pairs.

Choose two ordered lists of $m$ blocks independently and concatenate each list to form $U$ and $V$. The two allowed 24-bit blocks and their descriptor words are

```text
a  010000100100001011100010
b  010000101111011011100010
w  SSRRSSRRSSRRSSRRSRSSRSRR
c  SSRSRRSRSSRRSSRRSSRRSSRR
```

Around the ring put $U$ followed by the plain reversal of $V$, including reversal within each block. The resulting descriptor word is $w^m c^m$, where a power denotes repetition and $c$ is the reversal of $w$ with R and S exchanged.

**Why the assignment is constant.** The two ring paths at a root are constitutionally identical. Under CIP Sequence Rule 4b, compare each arm's successive auxiliary descriptors with the first auxiliary descriptor on that same arm. For these uniform rings, this reduces to comparing bits on each arm with the first bit on that arm. At the first distance where exactly one arm matches, that arm wins. A root gets R if its bit differs from the indicator that the forward arm wins, and S otherwise. This is the uniform chlorine case of the [ring priority algorithm](../../tools/halocycloalkane_priority.py).

The [executable certificate](../../validation/ring-chronology/check_ring_chirality_fibres.py) reads the original slide’s two methyl patterns in the authors’ drawing order and also checks the chlorine analogues. The finite check can be repeated directly from the four displayed words. Inside each forward block, apply the comparison at distances 2 and 3. At an edge, supply three bits from the neighboring block. Allow forward–forward, forward–reversed, reversed–reversed and reversed–forward junctions, independently choosing either block on each side. In every permitted window the arms first differ in match status at distance 2 or 3. Reading the 24 root assignments gives $w$ in either forward block and $c$ in either reversed block. A radius-three window cannot meet both ends of a block, so these comparisons suffice for every $m$.

**Why the configurations are distinct.** In the cyclic descriptor word the eight-letter sequence `RSRRSSRS` occurs exactly once. Checking the 24 starts in the first block of each ordered pair $ww,wc,cw,cc$ finds it only in $wc$, four letters before the junction. The unique occurrence fixes the rotation. A rotation relating two configurations must carry each assigned descriptor to the descriptor on the corresponding carbon. Because the two inputs have exactly the same indexed output, such a rotation fixes the unique marker and must be the identity. A numbering reversal also complements the bits. Every input has fewer than $24m$ ones except the unique input using $b$ throughout, which has exactly $24m$. This follows from the block weights 8 and 12. Thus complemented reversal cannot identify *distinct* inputs either. The two lists can be recovered by cutting the indexed input into blocks, giving $2^m × 2^m$ distinct configurations.

**Which are achiral?** Plain reversal takes the pair $(U,V)$ to $(V,U)$. Distinct ordered pairs represent distinct configurations, so a configuration is superimposable on its mirror exactly when $U=V$. There are $2^m$ diagonal choices. Each remaining choice pairs with its transpose. For example, at 48 carbons the construction gives two achiral configurations and one enantiomeric pair, all with the same assignment at matched locants.

This result concerns the configuration of an individual molecular graph. It does not predict a sample's optical rotation, enantiomeric composition, conformer populations or the synthetic accessibility of these rings. Nor does the lower bound count every configuration that might share the assignment.

## Even face populations and molecular chirality can agree

Suppose exactly $k$ of the $2m$ blocks are b. Every one of the $\binom{2m}{k}$ choices has $16m+4k$ chlorines on the chosen face. If $k$ is odd none of the choices is diagonal. If $k$ is even, exactly $\binom{m}{k/2}$ are diagonal and achiral. The other choices come in mirror pairs.

For $m=5$ and $k=4$, the very same 240 letters and the very same face populations (96 and 144) admit **10 achiral configurations and 100 enantiomeric pairs** within this construction. Thus even an accurate measurement of the face populations could leave the chirality question unresolved. Without the population constraint there are 32 achiral configurations and 496 mirror pairs. A lossless supplement to the identical descriptor vector needs at least $2m$ binary decisions in the worst case to distinguish the $4^m$ inputs.

[Recovery from connected relative faces and one absolute descriptor](ring-configuration-recovery.md) answers the complementary question of which stereochemical observations are sufficient. No unqualified statement about preferred-name uniqueness or historical priority follows from these calculations.

The independent RDKit 2025.09.6 replay also assigns the identical 240-letter sequence to three explicit 96:144 configurations, an achiral example and both members of one enantiomer pair. The finite sample confirms 720 site assignments. The block proof gives the counts for arbitrary $m$. Astra agents audited the counting and inverse calculation. Fable questioned the use of primitivity across different inputs. The rotation argument uses equivariance of CIP under atom relabelling together with the single shared indexed marker.
