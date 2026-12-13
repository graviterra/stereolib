# What a second sign can encode

[**Try seven letters**](https://www.graviterra.org/stereolib#sl-signs) · [Lean theorems](../../TetraStereo/Combinatorics/ContactEleven.lean) · [All accepted reports](../papers/data/sparse-frontier/reports/signs.json) · [Replay](../../validation/ring-chronology/check_sign_readings.py)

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

## How to verify the counts

[ContactEleven](../../TetraStereo/Combinatorics/ContactEleven.lean) contains eight kernel-only checks. Its two support theorems characterize exactly which sets of E positions are attainable for the specified half-difference equations. A reduction modulo five leaves four free ternary values in each case. The [build record](../papers/data/sparse-frontier/checks/eleven-verified.txt) includes the source hashes. Local paths and temporary process identifiers are abbreviated.

The independent Python check tries all 2,187 and 177,147 ternary rows for the two half-difference equations, plus all 16,384 assignments to the 14 signs in the seven-site two-sign model. Run from the repository root with Python 3.10 or later.

```sh
python3 -B validation/ring-chronology/check_sign_readings.py
```

These checks characterize the displayed equations. A claim about the best possible equation across a class of models requires a separate argument. The [signed-lift search](../../validation/ring-chronology/check_difference_rigidity.py) and [results](../papers/data/sparse-frontier/reports/rigidity.json) describe additional finite tests. The [32-site study](ring-windows.md) gives a related example where the placement of observations determines how much they reveal.
