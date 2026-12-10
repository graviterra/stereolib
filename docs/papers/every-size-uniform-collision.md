# Uniform halogen rings lose configuration information at every size from eight

Consider a saturated carbon ring carrying one halogen and one hydrogen at every carbon. Use the frame (previous ring carbon, next ring carbon, halogen, hydrogen) for its binary hands. If the halogen is the same everywhere, two diastereomers have the same descriptors at every numbered site for each size $n\ge8$. The same witnesses work with two strictly alternating halogens at every even size $n\ge8$. The [earlier census](complete-ring-descriptor-collisions.md) found injectivity for uniform rings through seven and supplied collisions at multiples of eight.

## One pair for every size from sixteen

Set $k=n-9\ge7$. The two rows below use concatenation, with $1^k$ denoting a run of $k$ ones.

| Hands at sites 0 through 6 | Middle run | Last two hands |
|---|---|---|
| `0100000` | $1^k$ | `00` |
| `1111000` | $1^k$ | `00` |

Both give the indexed descriptor word $\mathtt{SSRRSSR}\,\mathtt S^{\lceil k/2\rceil}\mathtt R^{\lfloor k/2\rfloor}\,\mathtt{SR}$. The numbers of ones are $k+1$ and $k+4$. They differ, and their sum exceeds $n$. Ring isomorphism, even after taking a mirror image, can only preserve or complement the total number of ones. This proves the two rows describe diastereomers.

**Local rule.** At a focus $i$, compare the hand at $i+d$ with the hand at $i+1$, and the hand at $i-d$ with the hand at $i-1$. Start at $d=2$ and stop at the first depth where the equalities have different truth values. The descriptor is R exactly when the focus bit differs from the positive-arm truth value. This is the [uniform-ring Rule 4b test](complete-ring-descriptor-collisions.md). It also applies to alternating halogens. Reflection through any focus preserves the constitution, and at every auxiliary site the inward route retains a real carbon where the outward route terminates in the duplicated focus. The halogen outranks both carbon routes on either arm. Thus the same auxiliary hand comparison applies, regardless of which halogen is attached.

**Fixed sites.** Here are the first deciding depths, grouped by their positions in each row.

| Prefix | Seven prefix sites | First run site | Last run site | Final two sites |
|---|---|---:|---:|---|
| `0100000` | 2, 4, 2, 2, 4, 2, 5 | 6 | 4 | 3, 3 |
| `1111000` | 3, 2, 2, 6, 3, 6, 3 | 4 | 3 | 2, 2 |
| Descriptors | S, S, R, R, S, S, R | S | R | S, R |

These comparisons can be checked directly at $k=7$. Through depth six, none of these comparisons traverses the entire run, so their inputs remain the same when the run grows.

**Interior of the run.** Both nearest neighbours of an interior site are ones. If the distances to the two flanking zeros differ, the nearer zero decides the comparison. A zero reached first on the negative arm gives S, and one reached first on the positive arm gives R. For odd $k$ the central site reaches both zeros together. In the first row the positive arm crosses three zeros before returning to one, while the negative arm crosses five. In the second row the respective lengths are two and three. Thus in both rows the positive arm returns to one first and the central descriptor is S. This finishes the proof for every $k\ge7$.

## The eight smaller witnesses

| Size | First hands | Second hands | Common indexed descriptors |
|---:|---|---|---|
| 8 | `00010010` | `11001100` | `RSSRRSSR` |
| 9 | `000010010` | `000100001` | `RsSSRRSSR` |
| 10 | `0000100100` | `1101000010` | `RSSSRRSSRR` |
| 11 | `10100001000` | `11001010000` | `RSSRRSSRRSS` |
| 12 | `000010000100` | `110100000010` | `RSSSRRRSSSRR` |
| 13 | `0000010001001` | `1010100010000` | `RRRSSRRSSRRSS` |
| 14 | `00010000000010` | `11010000000010` | `RSSSRRRRSSSSRR` |
| 15 | `101000000100000` | `111000001000000` | `RSSRRRSSSRRRSSS` |

The unordered populations of the two faces differ between the two rows of each pair except at size nine. There the minority face has two sites separated by three ring edges in the first configuration and four in the second. This distance also survives graph isomorphism and mirror inversion. The lowercase s in the nine-site descriptor word is significant.

The [witness generator](../../tools/every_size_ring_collision.py) returns the two indexed hand strings. The [checker](../../validation/ring-chronology/check_every_size_ring_collision.py) compares the forward assignments through size 80 and checks independently labelled RDKit molecules from size eight through eighteen, including the even alternating F/Cl controls. The uniform-ring proof extends beyond these finite checks.
