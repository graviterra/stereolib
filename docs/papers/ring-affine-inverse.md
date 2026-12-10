# An exact inverse for indexed descriptors on saturated C/O/S rings

For a known constitution and a proposed complete indexed CIP array, how many configurations give precisely those descriptors? In the [C/O/S monocycle reader](heterocycle-ring-recovery.md) this question reduces to a disjoint sum of solutions of binary linear equations. The method returns the actual indexed hand words in compact form, counts the distinct molecular configurations, and detects impossible arrays. It also applies when the ring admits several constitutional reflections.

The domain is the ordinary-isotope saturated single cycle in the [forward implementation](../../tools/heterocycle_ring_recovery.py). Ring atoms are carbon or divalent O/S. The supported nonstereogenic pendant trees and the graph reader's valence and stereochemistry restrictions are unchanged. An active site is a carbon with two constitutionally distinct pendant trees. Its hand is specified even if the resulting descriptor is absent. An equal-side carbon or an O/S linker has no hand. Molecular equivalence below means configuration-preserving graph isomorphism, with no conformational or experimental assertion.

## Where the linear equations come from

Choose a positive direction around the cycle and order each active site's two pendants by their distinct constitutional keys. The bits $h_j$ in the frames (previous, next, first pendant, second pendant) are the $A$ variables, one per active site. Convert a hand supplied in the opposite pendant order by complementing that bit. Use 1 for R and 0 for S, with the same numerical convention for r and s while retaining case separately. All sums in the comparison formulas are modulo two.

A strictly ranked focus gives a primary bit $h_i+c_i$, where $c_i$ is the parity of the permutation sorting its four constitutional keys. A target uppercase letter imposes one linear equation. Any other output there is impossible. An inactive site must have no descriptor and imposes no equation. A tied active focus has equal constitutional keys only for its two ring arms. Once a winner is specified, the sign bit of its output is

$$h_i+b_i+w,$$

where $w=1$ means the positive arm wins. Compute $b_i$ once by assigning hand zero and choosing the negative arm as winner. Changing the winner interchanges precisely the two tied slots and reverses the sign. This calibration also covers pendants ranking above, below or between other ligand ranks.

Fix such a focus. In the original unrolled digraph let $d$ range in increasing order over depths $1,\ldots,n-1$ at which the positive arm has an active occurrence. Constitutional reflection guarantees that the negative arm has a donor at the same depths. Both occurrences have strict constitutional rankings, including any occurrence-specific change caused by the distance to a terminal duplicate. Calculate the two sorting parities $c_d^+,c_d^-$ on the original occurrence keys. Their auxiliary bits are

$$P_d=h_{i+d}+c_d^+,\qquad N_d=h_{i-d}+c_d^-.$$

Indices are modulo the physical ring length. Repeated occurrences of the same atom use the **same** variable, including when the two donors are the antipode. No independent auxiliary hand is introduced. In the canonical pendant frames reflection exchanges the cyclic slots and preserves the pendant ordering, so $P_d+N_d=1+h_{i+d}+h_{i-d}$. The construction works directly with the two occurrence constants as well.

If there is no donor, only an absent descriptor is possible, for either focus hand. Otherwise write $t$ for the first donor depth. Define

$$D_d=P_d+N_d+P_t+N_t.$$

This affine expression is 1 exactly when one arm matches its reference at depth $d$ and the other does not. The positive arm matches its reference when $1+P_d+P_t=1$. The alternatives for a target at this focus are as follows.

| Target | Required equations and winning arm |
|---|---|
| R or S | Choose a later donor $d$. Set $D_e=0$ at every donor strictly between $t$ and $d$, and $D_d=1$. This is the first Rule 4b decision. Set $w=1+P_d+P_t$ and require $h_i+b_i+w$ to equal the target bit. |
| r or s | Set every later $D_e=0$ and $P_t+N_t=1$. Rule 5 chooses the arm whose reference is R, so $w=P_t$. Require $h_i+b_i+w$ to equal the target bit. |
| Absent | Set every later $D_e=0$ and $P_t+N_t=0$. There is no winner or output sign equation. |

The symbol $w$ in the table is an affine expression to substitute, not an extra free variable. If the reference is the only donor, the uppercase row has no alternatives and the other two rows have no later-depth equations. When several depths are possible for an uppercase target, their solution sets are disjoint. A word cannot have two first decisions at one focus.

For efficiency it suffices to use depths through the physical midpoint. The first donor is there if any donor exists. For each later depth beyond the midpoint its donor pair is the reversal of an earlier pair. The expression $P_d+N_d=1+h_{i+d}+h_{i-d}$ has the same value at the two depths. Thus no new first difference is possible after the midpoint, regardless of how the individual occurrence priorities change. Retaining all depths instead yields the same solution set.

## Solving and counting without generating all hands

Impose all fixed equations and intersect the alternatives across the uppercase tied foci. Each surviving simultaneous choice is a single affine system $Mh=b$. Row reduction gives either inconsistency or a particular word and a basis for the nullspace. Every word in that translate has exactly the target descriptors, and the alternatives exhaust the inverse because the forward reader either has a first differing comparison or reaches its final rule. Different nonempty leaves are disjoint even if they happen to have the same dimension. The exact indexed count is therefore

$$\sum_{\text{consistent leaves}}2^{A-\operatorname{rank}M}.$$

An implementation can add rows incrementally, rejecting a branch immediately when elimination produces $0=1$. For an uppercase focus, visit candidate depths in chronological order, carrying earlier equalities forward. If $D_d$ is already determined, only its possible outcome needs visiting. All arithmetic is exact; a basis describes all answers without listing them.

**When no search is required.** If every uppercase target is at a constitutionally strict focus, there is at most one affine system. The indexed count is zero or a power of two, even on a ring with many tied active foci. This includes all arrays containing only lowercase descriptors and absences. The conclusion is about indexed hands and need not hold for molecular counts. More generally, if only $k$ uppercase targets are at tied foci and each has at most $L$ candidate decision depths, at most $L^k$ systems need solving when $k>0$. For fixed $k$ the procedure is polynomial in the input and precomputed occurrence data. It makes no polynomial-time claim when $k$ grows with the ring. A count of 1,287 indexed preimages, for example, cannot come from one affine system: its binary expansion requires at least five nonempty affine leaves. This illustrates why one should retain the first-decision alternatives.

## From indexed words to distinct molecules

Let $G$ be the constitutional rotations and reflections of the cycle preserving the ring atom types and unordered pendant keys. Other graph automorphisms act only inside side trees or exchange constitutionally equal pendants at inactive sites and act trivially on these variables. In the chosen frames, a cyclic rotation permutes the variables and a cyclic reflection both permutes and complements them. For a symmetry $g$ write $s_g=0$ or 1 accordingly. A word is fixed exactly when

$$h_{g(j)}+h_j=s_g\qquad\text{for all active }j.$$

Let $y$ be the proposed indexed output and take *only its stabilizer* $H=\{g\in G:g y=y\}$ in this count. A renumbering permutes the R/S/r/s/absent letters without complementing them. If two words both giving $y$ describe the same molecule, any symmetry taking one to the other necessarily belongs to $H$ by equivariance of the forward comparison. Conversely every $H$-orbit in the inverse is one molecule. For each $g\in H$, impose its displayed fixed-word equations alongside the inverse equations and calculate the resulting indexed count $F_g$ by the same disjoint sum. Burnside's lemma gives exactly

$$\frac{1}{|H|}\sum_{g\in H}F_g$$

molecular configurations. Dividing the indexed count by the whole group or even by $|H|$ alone can be wrong when some words have symmetries. This method also works with no active sites, when all constitutional motions act trivially.

**Optional chirality count.** Physical mirror inversion $J$ complements every hand at fixed locants. Its output operation $J_y$ exchanges R with S and preserves lowercase letters and absences: reference matches survive, while an opposite-reference Rule 5 winner switches arms and cancels the focus-hand flip. For every $g\in G$ sending $J_y(y)$ back to $y$, count solutions in the inverse satisfying $h_{g(j)}+h_j=1+s_g$ at every active site. Sum these counts and divide by $|H|$. This gives the number of achiral molecular configurations in the inverse. Indeed, each counted fixed word is isomorphic to its mirror. For any achiral word the symmetries taking its mirror to itself form a coset of its stabilizer in $H$. Summing over every word in that molecule's $H$-orbit therefore contributes exactly $|H|$. If no symmetry brings the mirrored output back, every molecule in the inverse is chiral and its partner is outside this indexed inverse.

This result is an inverse of the stated forward rules, not an enumeration of conformers, and does not require an isotope mark, a canonical atom numbering, or guessing hands at sites whose CIP descriptor is absent.

### Partial observations and atom correspondence

For a partial observation at fixed locants, omit the equations for unobserved outputs to count compatible **indexed** hands. For molecular counting, the subgroup preserving the observation need not capture every equivalence: a motion can take one compatible word to another even though it moves the set of observed locants. If the question counts each molecule once whenever *some* numbered presentation matches the partial observation, let $S$ be the compatible indexed set and replace it by its saturation $\bigcup_{g\in G}gS$. This union is $G$-invariant and Burnside applies to it using the full constitutional group. Overlapping translates must be counted as a set, for example by disjoint union or inclusion–exclusion. If external labels physically distinguish the observed atoms, use only the symmetries preserving those labels instead. For a complete target the target-stabilizer argument above already accounts for every equivalence within its inverse.
