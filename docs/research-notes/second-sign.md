# What a second sign can encode

[Research note](sparse-note.pdf) · [Replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sparse-frontier.zip) · [**Try seven letters**](https://www.graviterra.org/stereolib#sl-signs) · [Lean theorems](../../TetraStereo/Combinatorics/ContactEleven.lean) · [All accepted reports](../papers/data/sparse-frontier/reports/signs.json) · [Replay](../../validation/ring-chronology/check_sign_readings.py)

Two arms extend from a double bond. In this ideal ring model each arm has a depth sign, +1 or −1. Equal signs read Z. Opposite signs read E. The signs also enter an equation that checks whether the ring closes.

Suppose we replace each sign pair by half its difference. The result is zero at Z and either +1 or −1 at E. We can still read every E and Z. But at a Z site we can no longer tell two positive signs from two negative ones. That choice can matter when testing closure.

## A report that separates the models

Give seven sites the three-bit labels 1 through 7, in that order. Choose three input bits. Each label selects the input bits at its set positions. Write E when their sum is odd and Z otherwise. There are eight target reports. They consist of all Z and seven ways to place exactly four E letters.

Try **EEEZZZZ**. It cannot be one of the eight targets. Yet the equation using the differences with weights **1, 5, 6, 25, 26, 30, 31** admits it, because 1 + 5 − 6 = 0. The remaining four sites contribute zero. A [two-sign construction](../../tools/affine_ring_closure.py) uses both arm signs separately and admits exactly the eight targets. These are two choices of closure equation. The comparison does not describe remeasuring a particular molecule.

| Explicit equation | Target reports | Additional reports | Total |
| --- | ---: | ---: | ---: |
| Seven sites, both signs | 8 | 0 | 8 |
| Seven sites, half-differences | 8 | 7 | 15 |
| Eleven sites, half-differences | 8 | 6 | 14 |

For the last row, append labels 2, 3, 6 and 7 in that order, repeating four readings in every target. The equation changes along with the labels. The six additional reports can be inspected in the [exact lists](../papers/data/sparse-frontier/reports/signs.json).

## One extra report can force three more

Why does EEEZZZZ come with other answers? In the seven-site equation, take three signed rows that each pass the weighted sum test.

| Row | Signed values | Target |
| --- | --- | --- |
| A | 1, 1, 0, 1, 0, 0, −1 | EEZEZZE |
| B | 1, 0, −1, 0, −1, 0, 1 | EZEZEZE |
| C | 0, 1, −1, −1, 1, 0, 0 | ZEEEEZZ |

Add the three rows and halve each coordinate. You get **1, 1, −1, 0, 0, 0, 0**, the extra report EEEZZZZ. Now reverse the signs of A, B or both before adding. The results read **ZZEEZZE**, **ZEZZEZE** and **EZZEEZZ** respectively. Each passes the same equation and falls outside the target list.

[ContactDefect](../../TetraStereo/Combinatorics/ContactDefect.lean) proves why the four come together. The target reports must form a binary linear code with E as one. Every target must admit a row of zeros and signed ones in a common real linear subspace, with its E positions exactly the nonzero entries. Choose two such reports and their bitwise exclusive OR. If the half-sum produces an extra report, the four sign choices above give four distinct extra reports. The theorem also propagates this obstruction to triangles in every translate of the four-element plane within the code. Different triangles can produce overlapping sets of extra reports. The [build record](../papers/data/sparse-frontier/checks/defect-verified.txt) covers 14 kernel-only checks.

## Why six extra reports is a sharp bound

Under those same hypotheses, suppose a half-sum falls outside the target code. If there are **N** target reports and **f** extra reports, then

**f(f − 1) / 2 ≥ 2N − 2.**

The left side counts unordered pairs of distinct extra reports. The proof counts how often two extra reports differ by a target word. [ContactPairs](../../TetraStereo/Combinatorics/ContactPairs.lean) proves the bound, and shows that among codes with at least eight targets, six extras are possible only at eight targets. Its [build record](../papers/data/sparse-frontier/checks/contactpairs-verified.txt) covers nine kernel-only checks.

With eight targets the bound requires at least 14 pairs. Five extras produce only 10 pairs, so we need at least **six**. The eleven-site equation above achieves six. Here are three of its target rows, with the third report equal to the bitwise exclusive OR of the first two.

| Row | Signed values | Target |
| --- | --- | --- |
| A | 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1 | EEZEZZEEZZE |
| B | 1, 0, 1, −1, 0, 1, 0, 0, 1, 1, 0 | EZEEZEZZEEZ |
| C | 0, 1, 1, 0, 0, 1, 1, −1, −1, −1, −1 | ZEEZZEEEEEE |

Each has zero dot product with the [eleven weights](../papers/data/sparse-frontier/reports/signs.json). Their half-sum reads **EEEZZEEZZZZ**, one of the six extras. This verifies the defect hypothesis in this example. The support list and the general inequality are formal results. The substitution of these three rows is a direct calculation.

The same bound requires at least 9, 12, 17 and 24 extras for 16, 32, 64 and 128 targets respectively. It gives no such conclusion without the defect hypothesis.

## How to verify the counts

[ContactEleven](../../TetraStereo/Combinatorics/ContactEleven.lean) contains eight kernel-only checks. Its two support theorems characterize exactly which sets of E positions are attainable for the specified half-difference equations. A reduction modulo five leaves four free ternary values in each case. The [build record](../papers/data/sparse-frontier/checks/eleven-verified.txt) includes the source hashes. Local paths and temporary process identifiers are abbreviated.

The independent Python check tries all 2,187 and 177,147 ternary rows for the two half-difference equations, plus all 16,384 assignments to the 14 signs in the seven-site two-sign model. Run from the repository root with Python 3.10 or later.

```sh
python3 -B validation/ring-chronology/check_sign_readings.py
```

These checks characterize the displayed equations. The [full note](sparse-note.pdf) gives the separate argument for the optimum under the difference restriction. [ContactCoverage](../../TetraStereo/Combinatorics/ContactCoverage.lean) derives the defect when the covering space has no covering subspace of the target dimension. The [signed-lift search](../../validation/ring-chronology/check_difference_rigidity.py) and [results](../papers/data/sparse-frontier/reports/rigidity.json) describe additional finite tests. The [32-site study](ring-windows.md) gives a related example where the placement of observations determines how much they reveal.
