# How many cis/trans observations recover a ring when its face populations are known?

For the [independent block family](chirality-from-ring-descriptors.md), eight predetermined cis/trans readings distinguish all 210 configurations of the 240-carbon example with face populations 96 and 144. Seven cannot suffice, even if any two locants can be compared. Deciding only whether the molecule is chiral takes four predetermined readings in the same example.

## What a probe measures

Write the ring as a list $U$ of $m$ blocks followed by the plain reversal of another list $V$ of $m$ blocks. Both lists use the 24-site blocks $a,b$ of the [family construction](chirality-from-ring-descriptors.md). Let $q=2m$ and write $x_i=0$ for $a$, $1$ for $b$, indexing the blocks in the original order of $U,V$. These $q$ bits identify the configuration within the family, whose members have identical descriptors at every indexed carbon. The block weight $k$ counts copies of $b$. It gives the smaller face population $16m+4k$, including equality of populations at $k=q$.

At each site the face bit is fixed or equals its block bit plus a known constant modulo two. Thus any indexed cis/trans probe reads a constant, one bit, or the XOR of two bits, up to a known change of sign. Conversely, number the sites of each block from 1 through 24 in its original direction, even in the reversed half. Site 8 always has face bit zero and site 9 has face bit $x_i$. The adjacent pair 8–9 reads the single bit. Comparing site 9 of any two blocks reads their XOR, with trans encoded as one. Globally, site $r$ of block $U_i$ has locant $24(i-1)+r$ and site $r$ of $V_i$ has locant $48m+1-[24(i-1)+r]$. The indices are fixed before observing the sample. No physical access to an absolute face sign is assumed.

## Exact minimum for configuration recovery

Put $s=\min(k,q-k)$. The minimum size of a fixed panel that distinguishes every weight-$k$ configuration is $q-u$, where

$$
u=\begin{cases}
\lfloor q/(s+1)\rfloor & s\text{ even},\\
\lfloor(q+2)/(s+2)\rfloor & s\text{ odd}.
\end{cases}
$$

To prove this, draw a graph on the $q$ bits and one extra vertex of fixed value zero. Draw a bit–bit edge for an XOR and an edge to zero for a single bit. For any outcome, the assignments consistent with it differ exactly by flips of whole components disjoint from zero. Call these components ungrounded. If there are $h$ of them, a spanning forest requires $q-h$ edges, and those edges convey all component relations.

A nonempty union of ungrounded components of size $d$ can be flipped between two weight-$k$ assignments exactly when $d$ is even and $d\le 2s$. Indeed, put $d/2$ ones inside and $k-d/2$ outside. The inequality is exactly the condition that both counts fit. Conversely equal weights before and after the flip require precisely half the flipped sites to be ones. Thus every even component must have size at least $2s+2$, and any two odd components must have combined size at least $2s+2$. These conditions suffice because every positive even union contains an even component or two odd components.

For even $s$, put $L=s+1$. If all components under consideration have size at least $L$, they use at least $hL$ bits. If an ungrounded component has size $a<L$, it is odd. Every other ungrounded component has size at least $2L-a$, so for $h\ge2$ the same bound follows. For $h=1$ the claimed upper bound on $h$ holds directly since $q\ge L$. Conversely take $u$ odd components of size $L$, grounding any leftover bits by individual readings.

For odd $s$, put $L=s+2$, also odd. Any exceptional ungrounded component of size $a<L$ is odd and has $a\le L-2$. Every other odd component has size at least $2s+2-a\ge L$, and every even one has size at least $2s+2\ge L$. The exceptional component together with any second uses at least $2s+2=2L-2$ bits. Hence for $h\ge2$ at least $hL-2$ bits are needed. For $h=1$ the bound $h\le\lfloor(q+2)/L\rfloor$ again holds directly. Attain it with one odd component of size $s$ and $u-1$ odd components of size $s+2$, grounding all leftovers. In both constructions a tree on each odd group supplies its relative readings. They leave at least one ungrounded group even at the central weight. At $k=q/2$, however, **bit–bit XORs alone cannot recover the configuration**. Complementing all block bits preserves every XOR and the weight, and produces a distinct family member. An edge to the fixed vertex remedies this ambiguity.

For $m=5$, $k=4$, form two groups of five, one for $U$ and one for $V$. Within each list compare site 9 of its first block to site 9 of each of its four other blocks. In global locants these are four comparisons from 9 to 33, 57, 81 and 105, and four from 232 to 208, 184, 160 and 136. Each group can be reconstructed up to complementation. Flipping one group changes the weight by an odd amount. Flipping both would send weight four to six. Exactly one reconstruction has weight four, and the theorem proves that these eight observations are optimal.

## Deciding molecular chirality

The mirror exchanges $U$ and $V$, so achirality means that every matched pair of block bits agrees. Without a weight constraint the $m$ direct XORs decide this. Fewer cannot suffice even adaptively. On the all-zero input, the observations impose at most one linear condition per reading. The assignments yielding that transcript form a subspace of dimension at least $2m-t$ after $t$ readings. For a correct achiral answer this subspace must lie in the $m$-dimensional subspace $U=V$.

At known odd weight every input is chiral. At weight zero or $q$ the unique input is achiral. These cases require no comparisons. At each remaining even weight the exact **fixed-panel** minimum is $m-1$. Read any $m-1$ of the matched XORs. The XOR of all $m$ is $k$ modulo two, so the last is determined.

For the lower bound a fixed panel of at most $m-2$ readings touches at most $2m-4$ variable bits. At least four bits are untouched, hence are ungrounded singleton components. Choose two of them from different matched pairs. Construct an achiral input by setting one chosen pair to ones and the other to zeros, filling exactly $k/2-1$ of the remaining $m-2$ pairs with ones. This is possible for every even $2\le k\le 2m-2$. Flip only the two chosen bits. The weight and every reading remain unchanged, but both chosen pairs now mismatch. Thus the panel cannot decide chirality.

These minima concern indexed, error-free binary observations on this specified set of configurations. They do not give the cost of an experimental assay or address other configurations that share the descriptor sequence.

Fable independently derived the component-size bound. Its suggestion that XORs of variable block bits always suffice fails at central weight. The grounded case in the proof handles that ambiguity. Astra assisted in deriving and reviewing the proof.

The [independent finite check](../../validation/ring-chronology/check_weighted_ring_face_panels.py) tests every panel component type at each weight through ten blocks and replays the stated global locants on all 210 hand words.
