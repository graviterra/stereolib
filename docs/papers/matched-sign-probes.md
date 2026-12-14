# One measurement chosen after a reading can replace three fixed ones

[Try the experiment](https://www.graviterra.org/stereolib#sl-probes) · [The two systems, Section 10](../research-notes/rankseven-note.pdf) · [Exact checker](../../validation/ring-chronology/check_ring_matched_probes.py) · [All 16 patterns](data/rankseven/reports/probes.json)

Five lamps each compare two signs. A lamp lights if they disagree. Two systems of 64 signs each produce exactly the same 16 even lamp patterns. Even if you look at all ten signs behind the lamps, the two lists of possible observations agree, including multiplicities.

**If at least one lamp is on, one extra comparison always tells the systems apart when you pick its location after seeing the pattern. If you must pick locations in advance, the minimum is three.** When all lamps are off, the full rows agree. Even reading all 64 signs on that trial cannot identify the system.

## What is being measured?

The two candidate systems, including their coordinate numbering, are known. Both use the modified positions of the matched comparison in Section 10. Each trial supplies one lamp pattern. Each additional measurement compares a single hidden sign with the sign at position 0. This convention makes the answer independent of reversing every sign. Nothing can change between comparisons.

The observed pairs, in order, are (0, 31), (16, 47), (32, 63), (48, 14) and (8, 15), with numbering from 0. Because five positions copy five others, fixing the sign at 0 fixes all ten observed signs from the lamp pattern. The remaining signs follow uniquely in each candidate system. For the cubic system the checker enumerates all sign solutions of the mapped span by rational elimination. For the majority system it fills the six outputs from the three majority equations, then copies position 0 to the unused positions.

## The finite proof

For each pattern, orient both rows so that position 0 is positive. Mark every position where the two rows differ. All marks lie among the 54 unobserved positions. Every nonzero pattern has at least one mark. Choosing any marked position distinguishes the two explanations. Zero extra measurements cannot work since the observed signs agree.

For a fixed plan, a pattern is distinguished exactly when a chosen position is marked in its row. Exhausting the subsets gives the following counts.

| Fixed positions | Plans checked | Most nonzero patterns distinguished out of 15 | One best plan |
| ---: | ---: | ---: | --- |
| 1 | 54 | 10 | 2 |
| 2 | 1,431 | 14 | 2, 6 |
| 3 | 24,804 | 15 | 1, 2, 56 |

Exactly **1,534** triples distinguish all 15 nonzero patterns. You can restrict even the adaptive choice to the three positions 1, 2 and 56. Look up which one differs for the observed pattern and measure that one.

The JSON stores the pinned rows as hexadecimal bit masks. A set bit means a negative sign. Bit 0 is the least significant bit. The five-character pattern lists the pairs in the order above. Run `python3 -B validation/ring-chronology/check_ring_matched_probes.py` from the package or project root to regenerate the counts.

This calculation is specific to the two mathematical tables with the chosen correspondence. It permits neither arbitrary joint queries nor repeated trials on changing states. It makes no claim of chemical realizability or historical priority.
