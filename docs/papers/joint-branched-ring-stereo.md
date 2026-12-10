# Three ring descriptors that can occur in every pair but never together

Consider 1,2,3,4-tetrafluorocyclobutane with all four ring-carbon hands unspecified. Number the sites 0 through 3 around the cycle. Ask for **r at 0, R at 1 and r at 2**. Every pair of these requirements can be fulfilled. No completion fulfills all three.

| Required descriptors | Completions out of 16 |
|---|---:|
| Each single requirement separately | 4 each |
| r at 0 and R at 1 | 1 |
| r at 0 and r at 2 | 2 |
| R at 1 and r at 2 | 1 |
| All three | 0 |

The counts distinguish labeled physical parity choices. Symmetry-equivalent frames can contribute separately. The zero is independent of this multiplicity convention. The example concerns configurational input to the descriptor calculation and makes no claim about equilibrium populations or synthetic accessibility.

## Counting on a shared ring

The domain and chemical comparison are those of the [branched carbon monocycle calculator](branched-cycloalkane-stereo.md). Each missing geometry at a carbon with distinct sides introduces one binary variable. Occurrences of that carbon on both unrolled walks and in comparisons rooted elsewhere all refer to this variable. Known hands are constants. A site with equal sides contributes no variable.

For a fixed focus, each auxiliary R/S bit is the physical hand XOR a constant from its local priority order. When the two arms tie constitutionally, take the first auxiliary on each arm as its reference. At each subsequent paired position let the two unlike-reference indicators be the current bits XOR their respective references. Rule 4b decides at the first position where those indicators differ. The XOR of the indicators is therefore an affine condition for deciding at this position, and the winning direction is fixed by the first arm's unlike-reference bit. If no position decides, opposite reference bits invoke Rule 5. Equal or absent references leave a tie. A constitutional decision or equal-side focus is handled by a single unconditional event.

Thus the condition for using event number *j* is a list of affine equations over GF(2). All previous conditions must be zero and the current condition must be one. For an event of the required case, requesting a particular letter adds one more affine equation, namely its output bit. A tied output needs no letter equation.

**Counting theorem.** Choose one event at each requested site, discard combinations with a wrong output or inconsistent equations, and let *r* be the rank of all equations in a remaining combination. Its contribution is 2 raised to the power *u − r*, where *u* is the number of unknown physical hands. The sum of these contributions is the exact number of compatible completions.

**Proof.** For every completion, the first true event at each focus is unique and exists because the final event is unconditional. This partitions the completions by event tuples. Within one tuple the shared affine equations are precisely the event and output constraints just described. Gaussian elimination gives either an inconsistency or an affine solution space of dimension *u − r*. The cells are disjoint, so the counts add.

The [implementation](../../tools/joint_branched_ring_stereo.py) explores these intersections depth first, visits short event lists first, and abandons inconsistent prefixes. For *k* requested sites and ring length *n*, each list has O(*n*) entries. After preparing the chemical keys, the search has at most O((*n* + 1)ᵏ) event combinations up to polynomial factors for traversal and elimination. This gives a polynomial bound for fixed *k*. When *k* grows there is no polynomial guarantee. Only the active traversal stack, affine bases and event lists need be retained.

## Reproduce the result

```python
from joint_branched_ring_stereo import joint_descriptor_count

pairs = [(1, 9)] * 4  # (H, F) at every ring carbon
hands = [None] * 4
assert joint_descriptor_count(pairs, hands, {0: "r", 1: "R"}) == 1
assert joint_descriptor_count(pairs, hands, {0: "r", 1: "R", 2: "r"}) == 0
```

Use `PYTHONPATH=tools` for the snippet. An omitted site imposes no constraint. A value of `None` in the request specifically requires an absent descriptor. A value of `None` in the hands leaves a distinct-side site's hand unspecified.

Run `python3 validation/ring-chronology/check_joint_branched_ring_stereo.py` with RDKit installed. On RDKit 2025.09.6, 11,980 queried counts agreed with enumeration of 80 completed molecular graphs. These tests cover every request on up to three sites across five selected ring constitutions and two parity patterns per constitution. The reference labels come from RDKit's CIP labeler on atom-renumbered graphs. Additional controls check opposing requests at antipodal positions. This is computational corroboration of the restricted calculator and counting argument.

For a 65-carbon ring with (H,F) at every site and all hands unknown, the calculation gives **1,065,320,320** completions with R at 0, S at 1 and r at 2. The 25 counts for the pair of sites 0 and 1 sum to 2⁶⁵ and recover the respective single-site counts on summing over either index. This large example checks consistency without independently enumerating its completions.
