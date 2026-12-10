# How many cis/trans observations identify a ring with known R/S assignments?

Two further observations suffice for every complete indexed descriptor sequence in a fully substituted uniform CHCl octagon. Some sequences require both, even when only two molecular configurations remain. The counts below concern exact pair relations in a specified cyclic numbering. They do not assert that any given experimental method measures those relations.

## Two octagons with the same eight letters

For **RRSSRRSS** the [descriptor collision](ring-descriptor-collisions/README.md) has two molecular classes with chlorine face populations 6:2 and 4:4. Ask whether chlorines 1 and 2 are cis. If so, the class is 6:2. If they are trans, compare 3 and 5. A cis answer gives 6:2 and a trans answer gives 4:4.

Why can one comparison fail with only two alternatives? The 4:4 class occurs as the single indexed face word `01100110`. The 6:2 class occurs as `00001001`, `10010000`, `10111101` and `11011011`. For every one of the 28 possible pairs, at least one of these four words agrees with the 4:4 word on that pair. Atom numbering is part of the observation, and one must retain every embedding that gives the stated descriptor sequence.

For **RSRRSRSS**, the [2017 methyl-ring slide and its chlorine analogues](ring-descriptor-collisions/README.md) give a different reason for needing two comparisons. There are three compatible molecular classes. A trans relation at 1 and 3 selects `00101110`. If 1 and 3 are cis, compare 1 and 7. Cis selects `00011101` and trans selects `00011110`. The latter is achiral, and the other two form an enantiomer pair. Three outcomes cannot be distinguished by one binary answer. These face words use the slide numbering, clockwise from the upper-left carbon.

## Exhaustive census

Each entry counts distinct **indexed descriptor words** according to the minimum worst-case number of additional observations. The full alphabet is R, S, r, s and a dash for no descriptor. Rotations of the descriptor sequence are counted separately when the resulting strings differ.

| Ring size | Indexed descriptor words | Zero | One | Two |
|---:|---:|---:|---:|---:|
| 3 | 4 | 4 | 0 | 0 |
| 4 | 14 | 14 | 0 | 0 |
| 5 | 31 | 31 | 0 | 0 |
| 6 | 62 | 62 | 0 | 0 |
| 7 | 127 | 127 | 0 | 0 |
| 8 | 182 | 154 | 16 | 12 |
| 9 | 439 | 385 | 54 | 0 |
| 10 | 642 | 442 | 180 | 20 |

The [replay tool](../../tools/ring_face_query_plan.py) enumerates all 2,040 indexed face words of sizes 3 through 10 using the [published repository ranking calculation](halocycloalkane-priority.md). Within each descriptor group it identifies molecular classes under rotation and under reversal with simultaneous bit complementation. For any remaining candidate set the minimum depth is zero if all candidates represent one class. Otherwise it tries every pair that splits the set and takes one plus the smallest achievable maximum of the two branch depths. Any useful first observation is among the tested pairs, and both branches have fewer candidates. Induction proves the minimum. If no tree distinguishes different classes the depth is infinite. That case did not occur, as expected from [recovery using relative faces and an absolute descriptor](ring-configuration-recovery.md).

Run `python3 tools/ring_face_query_plan.py` for the census. Add `--word RRSSRRSS` or another complete sequence to print the compatible indexed inputs and an optimal decision tree. Its leaves use canonical molecular representatives, which can have a different numbering from the query.
