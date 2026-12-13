# When eight readings tell us more than 21

[**Move the reading window**](https://www.graviterra.org/stereolib#sl-window) · [Illustrated proof (PDF)](window-note.pdf) · [Download the study](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-windows.zip)

A drawing of a 384-carbon ring admits 256 complete E/Z reports on its 32 double bonds. Number them from 0 to 31 in the supplied order. Read consecutive sites, continuing at 0 after 31. Assume the starting position and direction are known.

**Eight letters identify all 32 if you start at 23, 24 or 27.** Start at 3, and even 21 letters leave two answers. The following two permitted reports agree from 3 through 23. The spaces mark the ends of that interval.

```text
A   EZE ZEZZEZEZEEZEZEZEZZEZE EZEZZEEZ
B   ZEZ ZEZZEZEZEEZEZEZEZZEZE ZEZEZEEE
```

The [difference](../papers/data/ring-windows/reports/windows.json) is at positions **0, 1, 2, 24, 25, 26, 27 and 31**. Inspect any one of those positions to decide between A and B. In particular, the next letter at site 24 resolves the tie. The 21-site stretch hides the same difference for every allowed report.

### Where should we start?

The reported letters may contain substitutions. The table gives the **minimum number of consecutive readings** that guarantees recovery of every allowed report, with the stated error bound.

| Up to this many incorrect letters | With a choice of start | All optimal starts | At every known start |
| ---: | ---: | --- | ---: |
| 0 | 8 | 23, 24, 27 | 22 |
| 1 | 17 | 14, 30 | 24 |
| 2 | 23 | 9 through 15 | 29 |
| 3 | 30 | 4, 7, 10, 13, 17, 21 | 31 |

With at most *e* errors the criterion is simple. Every pair must differ on **more than 2e** of the observed sites. Otherwise we can split the disagreements between the two records and produce a reading consistent with either. Conversely a reading within *e* errors of both implies at most *2e* disagreements. Even on the complete ring there is no guarantee for four errors. The minimum distance is eight.

The [independent checker](../../validation/ring-chronology/check_ring_windows.py) takes all 32,640 pairs of reports, collects their 255 distinct disagreement patterns and tests all 1,024 choices of start and length. It also counts exact matches for every visible reading. This is a finite calculation.

### Are the 256 reports exhaustive?

In the [signed closure equation](../papers/data/sparse-frontier/examples/cube/compiled.json) each site has two signs. Equal signs read Z, opposite signs read E. The weighted sum over all signs must vanish. The checker unpacks the integer weights into 24 digit rows. For each row, the sign pair at every site has coefficients of equal parity. The row sum divided by two is integral and its absolute value is strictly below the base used for that row. Taking successive remainders forces each half-sum to vanish. Reducing those equations modulo two gives **24 independent binary checks on 32 letters**. At most 256 reports can fit. The [explicit signs](../papers/data/sparse-frontier/examples/cube/lifts.json) attain the bound. The PDF gives the algebra.

The last eight sites run through all possible eight-letter strings exactly once. Each of the first 24 letters is the parity of three of those eight, as specified by the [generators](../papers/data/sparse-frontier/examples/cube/generators.json). This gives another way to reconstruct the report starting at 24.

### What if the drawing is missing?

The [two-drawing study](last-reading.md) compares this 256-report list with a [512-report list](walsh-note.pdf) on the same indexed constitution. It gives exact worst-case costs for fixed and adaptive readings.

### What the geometry establishes

The [projection](../papers/data/sparse-frontier/examples/cube/32-projection.json) is a synthetic, high-precision observation. The [molecular replay](../../validation/ring-chronology/check_dictionary_projection.py) recovers all 32 coefficient pairs from the projected data, checks the sign witnesses and tests a coordinate model for each report. RDKit [2025.09.6](../papers/data/sparse-frontier/reports/cube.json) and [2026.09.3](../papers/data/sparse-frontier/reports/cube2.json) each recovered all 8,192 letters from the 256 models. The compressed coordinates are in the ZIP.

The [construction](../../tools/dictionary_ring_closure.py) uses six intermediate binary sums. It needs no extra alkene sites on this example. An earlier construction used 48 extra fixed Z sites on this input. That count measures one implementation. The conclusions here concern indexed E/Z reports on this drawing. A report may have multiple spatial realizations. Experimental accessibility and general chemical completeness remain open.

The [construction tests](../papers/data/sparse-frontier/reports/dictionary.json) also cover 4,165 allocation cases and 6,460,160 sign patterns. They include a deliberately broken assignment that allows a forbidden report.

### What Lean checks

These eight modules contain 55 `assert_kernel_only` checks. The package includes source hashes and bounded build logs. The first two modules concern related representation questions. The remaining six support the general construction under its stated hypotheses.

| Lean module | Checks | Scope |
| --- | ---: | --- |
| [ContactGraph](../../TetraStereo/Combinatorics/ContactGraph.lean) | 5 | One signed equation representing the cuts of a connected graph. |
| [ContactRigidity](../../TetraStereo/Combinatorics/ContactRigidity.lean) | 3 | Reconstruction of ternary lifts from pivots under the support hypotheses. |
| [ContactSlack](../../TetraStereo/Combinatorics/ContactSlack.lean) | 9 | Sums available from signs at sites with zero half-difference. |
| [ContactPerturb](../../TetraStereo/Combinatorics/ContactPerturb.lean) | 5 | Restoring independence with one spare perturbation. |
| [ContactFeedback](../../TetraStereo/Combinatorics/ContactFeedback.lean) | 10 | Reusing disjoint sign groups to enforce parity checks. |
| [ContactGates](../../TetraStereo/Combinatorics/ContactGates.lean) | 8 | Integer equations for sums of two or three binary values. |
| [ContactDictionary](../../TetraStereo/Combinatorics/ContactDictionary.lean) | 9 | Evaluation of ordered binary sums and control of their discrepancies. |
| [ContactPacking](../../TetraStereo/Combinatorics/ContactPacking.lean) | 6 | Eliminating intermediate values and obtaining a single integer equation. |

In particular, `ContactPacking.one_equation` requires the dictionary, pivot and anchor conditions and disjoint nonempty groups whose labels sum to zero. The concrete coefficients, exact counts, geometry and coordinate readbacks have separate checks. The [rigidity experiment](../../validation/ring-chronology/check_difference_rigidity.py) and [its data](../papers/data/sparse-frontier/reports/rigidity.json) test a restricted representation on seven binary labels and extensions with repeated labels.

### Reproduce the counts

Run this from the repository root using Python 3.10 or later with assertions enabled.

```sh
python3 -B validation/ring-chronology/check_ring_windows.py \
  --cube docs/papers/data/sparse-frontier/examples/cube
```

Compare the output with the [full results](../papers/data/ring-windows/reports/windows.json). For the coordinate replay, follow the instructions in the [standalone package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-windows.zip).
