# A quadratic bound on inverse-map types for uniform branched carbon rings

Fix a saturated carbon cycle of size $n\ge3$ with the same two distinct admitted nonstereogenic pendant trees at every carbon. Use ordinary isotopes. Order the pendants by decreasing constitutional priority at every site, and record each hand in the frame (previous ring carbon, next ring carbon, higher pendant, lower pendant). Changing the supplied pendant order requires the corresponding hand-bit conversion. This argument concerns the complete indexed forward map of the [branched-ring reader](branched-cycloalkane-stereo.md), hence its molecular inverse on this domain. It places no bound on how many individual structures can share an output.

Let $D=\lfloor n/2\rfloor$. Up to a uniform interchange of the two lowercase output letters, there are at most

$$1+\binom{D}{2}$$

different complete maps on these common input coordinates across **all** choices of the two pendants. The bound also applies to different indexed collision relations, for which renaming lowercase letters changes nothing. Without allowing that renaming, twice the displayed quantity is an upper bound. The count is an upper bound; it does not assume every combinatorial possibility has a chemical realization.

## What the two ring ligands look like at an occurrence

Write $a>b$ for the two pendant keys. Let $K_0$ be the terminal duplicate-carbon key with rows $(6)$ and $(0,0,0)$. Define $K_{\ell+1}$ by placing a real carbon above the three child keys $K_\ell,a,b$, using the reader's [sorted row construction](../../tools/unicyclic_constitutional_priority.py). Thus $\ell$ counts real carbons before the duplicate. Relative to a root at position zero, the [two walks](../../tools/affine_ring_inverse.py) start with the duplicate key at opposite ends of the table. For each signed occurrence position $1-n\le t\le n-1$, their exact entries are

$$L[t]=K_{n-1+t},\qquad R[t]=K_{n-1-t}.$$

Indeed the increasing walk first stores $K_0$ at $1-n$ and applies one recursion per step. The decreasing walk first stores $K_0$ at $n-1$. In particular, both focus arms have key $K_{n-1}$. At positive distance $d$ the inward arm has $K_{n-1+d}$ and the outward arm has $K_{n-1-d}$. Negative occurrences interchange these two ring slots.

**Strict growth.** $K_1>K_0$ because the second row contains three real atomic numbers in place of three zeros. Replacing any child of a fixed parent by a strictly larger admitted key strictly increases the parent key, including when that child changes its position among the sorted siblings. Here is why concatenating sibling rows is safe. After matching all rows before a given depth, equal-prefix child keys form consecutive blocks in the sorted lists. Inside each block the current rows are sorted lexicographically. These rows have equal width: the preceding atomic numbers determine the number of outward children, and duplicate carbon contributes three phantom zeros just as a real carbon contributes three outward entries. A phantom is terminal. The same reasoning covers oxygen and the terminal atoms in the admitted pendant alphabet. At the first depth where the replacement differs, it stays in the same equal-prefix block and strictly increases one row there. Sorting these fixed-width rows and concatenating them strictly increases the block, while earlier rows and all other blocks at that depth are unchanged. A replaced child whose very first atomic number differs is the same argument with width one. Thus the parent key increases, and induction gives strict growth of the entire $K_\ell$ sequence. Neither pendant can tie any $K_\ell$: the latter has a terminal duplicate with explicit phantom children whereas real pendant trees have none.

## What reaches the descriptor

At distance $d$, define $m_d$ as the parity of the number of pendants strictly between $K_{n-1-d}$ and $K_{n-1+d}$. A pendant outside this interval is passed by both ring slots or neither; one inside contributes a single ranking inversion. Since the pendants themselves are in decreasing order, the positive and negative auxiliary R bits are, respectively,

$$h_{i+d}+m_d,\qquad 1+h_{i-d}+m_d,$$

with addition modulo two. At the focus a positive winner gives R bit $h_i+1$ and a negative winner $h_i$. The two focus ring keys are equal before the winner is selected, so an exterior pendant contributes zero or two crossings.

The first references are at depth one. At any later depth the difference between the positive and negative like/unlike comparisons is independent of $m_d$ and $m_1$, which appear twice and cancel. Consequently **the deciding depth, the case of every assigned descriptor, and every absence are independent of pendant choice for a fixed hand word**. The mirrored physical pairs beyond the midpoint repeat earlier pairs in reverse, so no first Rule 4b decision can occur there. Rule 4b only changes its winning arm from the zero-mask calculation when $m_d+m_1=1$ at its deciding depth; this flips the uppercase letter. If no Rule 4b comparison decides, the two references are opposite or equal independently of $m_1$. For opposite references the positive arm wins by Rule 5 exactly when $h_{i+1}+m_1=1$. Thus changing $m_1$ alone at fixed normalized mask swaps every lowercase r and s. Equal references give absence.

## Why there are so few masks

As $d$ increases from 1 through $D$, the interval between the two ring keys expands strictly at both ends. Each pendant enters at most once and never leaves. Its membership sequence is a suffix, possibly empty or full. The parity sequence $m_d$ is the symmetric difference of two suffixes and hence is the indicator of a single interval, possibly empty. The normalized mask $u_d=m_d+m_1$ starts with zero. If $m_1=0$, it is an interval in the depths $2,\ldots,D$. If $m_1=1$, the unnormalized interval starts at one, so its complement within the observed depths is a suffix, again an interval in $2,\ldots,D$. There are exactly $1+\binom{D}{2}$ formal choices including the empty interval. Combining this observation with the output formulas proves the bound. For $D=1$ there is no Rule 4b depth to mask.

Every uniform constitution here has the full dihedral group on its active cycle, with rotations permuting hands and reflections permuting and complementing them. Hence equal normalized masks yield identical molecular inverse counts after the stated lowercase relabelling, including identical answers to the global injectivity question. This does not extend unchanged to varying pendants or unequal gaps, where position-specific occurrence ranks can matter.
