# Two sites if you can see the pattern first. All seven if you can’t.

Imagine mounting sensors behind seven lamps. Each lamp compares two concealed signs. It lights up if they differ. A sensor reveals both signs in order. **The lamp pattern alone tells you nothing about which of two systems is running. Yet it tells you where to look.**

Both strategies get the full pattern for decoding. The only difference is whether you see it **before choosing sensor locations**. The goal is to recover the system and the entire signed row, including its overall direction. Neither strategy gets a prior distribution or a chance of error.

[Download the interactive experiment and replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seven-columns.zip) · [Starting equations](columns-note.pdf) · [Exact verification](../../validation/ring-chronology/check_seven_placement.py)

## Try to leave one site out

Sites are numbered from the left. Suppose site 2 is the only unmeasured site. Either of these rows could be present.

| System | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Lamps |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | ++ | **−+** | ++ | ++ | ++ | ++ | +− | 0100001 |
| B′ | ++ | **+−** | ++ | ++ | ++ | ++ | +− | 0100001 |

All six sensors agree. Even lamp 2 agrees. The same obstruction exists for every choice of omitted site.

## The two equations

A row has fourteen signs, each +1 or −1. Group them into seven ordered pairs. In each system keep the rows whose dot product with the indicated weights is zero.

~~~text
 A    (5,−13) (−31,−9) (−9,5) (−19,45) (33,−13) (−59,−7) (43,33)
 B′    (1,13) (−3,−27)  (7,13)  (15,41) (−15,−67) (−19,−35) (−19,−41)
~~~

B′ comes from the positive equation B in the three-page note by reversing **both** coefficients at sites 2, 5, 6 and 7. Reverse both signs at those sites to transfer any B row to B′. This leaves every lamp unchanged. The switch is relative to A. Applying a common change of convention to both systems would preserve the measurement problem.

Each equation realizes each even lamp pattern in exactly two opposite rows and realizes no odd pattern. The two systems share no row. Direct enumeration of the 8,192 rows starting with + in each equation checks these assertions by reversal symmetry. The verification below uses this finite calculation. The separate molecular drawings in the original study use different sign conventions.

## Why seeing the pattern first brings the cost down to two

Fix an even pattern. Pick one A row and one B′ row for it. Colour each site according to whether the two rows agree there. At any site they must agree in both signs or disagree in both, because the lamp is the same. Choosing the opposite representative just swaps the colours. Both colours occur, since otherwise the equations would share a row.

**Choose one site of each colour.** The relative sign between their first arms identifies the system. One of the two measured signs now fixes the overall direction. Both locations can be chosen together using just the lamp pattern. One site cannot suffice. Each system offers the same two possible ordered pairs there, related by reversal.

This reasoning applies to any two disjoint systems with exactly two opposite rows per common pattern. A fixed set works precisely when it contains both colours for every pattern. Equivalently, each pattern partitions the sites into two sets, and the sensor set must meet both sides of every partition.

## Why every fixed installation needs all seven

For each site the following pattern separates that site alone from the other six. Choose the representatives so that they agree on the six. The table gives a lower-bound certificate with seven rows.

| Isolated site | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Pattern | 1111000 | 0100001 | 1010101 | 1011100 | 1001011 | 1011010 | 1101100 |

Conversely, if a site is never isolated, removing just that site still leaves both colours for every pattern. **Having a singleton witness at every site is necessary and sufficient for needing all sites.** This proves the largest possible gap in this model at seven sites.

## How special is the example?

Keep A fixed and try every way to reverse whole pairs in B. Reversing all pairs together changes no system, leaving 64 relative choices. The replay checks all 64. In 41 cases there is a shared row, so identifying the system can fail even with complete measurements. In the other 23, two sites always suffice after seeing the pattern. The fixed minimum is five for 13 choices, six for nine choices and seven for just one choice, B′.

| What you get before picking locations | Systems | Worst-case sites needed |
| --- | --- | --- |
| Full lamp pattern | A and B′ | 2 |
| Pattern available only for decoding | A and B′ | 7 |
| Full lamp pattern | A and original B | 2 |
| Pattern available only for decoding | A and original B | 6 |
| No lamp pattern, later locations may depend on earlier answers | A and original B | 5 |
| No lamp pattern, all locations fixed | A and original B | 6 |

For the original A and B without lamps, if someone already knows the row and wants to prove it to you, the shortest certificate has three sites for 84 rows and four for 172. The [decision-tree calculation](../../validation/ring-chronology/check_seven_columns.py) addresses the harder task of finding the row yourself.

## Replay and scope

From the repository root or the extracted package, run the commands below with Python 3.10 or later. The second calculation checks the colour criterion directly against the four rows for each of the 64 patterns and all 127 nonempty site subsets, in both displayed comparisons.

~~~sh
python3 -B validation/ring-chronology/check_seven_columns.py
python3 -B validation/ring-chronology/check_seven_placement.py
~~~

The measurement result uses an elementary argument and exhaustive integer calculations. Lean checks algebraic properties of the underlying sign systems. This extension concerns prescribed sign measurements. It makes no claim about physical sensor access, chemical stability, or the historical priority of a general principle in learning theory.
