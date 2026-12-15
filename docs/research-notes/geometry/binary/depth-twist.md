# Identical counts after every deletion can hide different ring closures

[Geometry studies](../) · [Download the ZIP](../../packages/universal-binary.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean)

**Two failures of identification in the signed-jump model** · TetraStereo · 15 December 2026

[What the complete E/Z table remembers](signed-inverse.md) · [Lean proof of the sign switch and rank gap](../../../../TetraStereo/Combinatorics/UniversalDepthTwist.lean) · [Scalar enumerator](../../../../validation/check_ring_depth_twist.py) · [Reproduction package](replay.md)

A network has internally disjoint paths between two poles. Each step of magnitude $w$ reads E for the two displacements $\pm w$, or Z for zero with two hidden sign choices. A word specifies the letter at every step. With one anchored height in each connected component, count all signed lifts after summing over the common depth difference of the poles. In particular one unused isolated vertex contributes a factor of one.

## The eight-site example runs both ways

Take the [synthetic projection](../../../../validation/fixtures/ring-support-c68.json) of the three paths A, B and C with the eight sites in order. One original jump unit is 0.02 Å. Across all words A can reach $0,\pm128,\pm256$ and B can reach $0,\pm130,\pm260$. Their only common value is zero. Write $P_d(w)$ for the number of lifts of word $w$ on path $P$ at signed depth $d$. Then
\[
 T(a,b,c)=\sum_d A_d(a)B_d(b)C_d(c)
          =A_0(a)B_0(b)C_0(c).
\]
The full count tensor has rank **one** across paths. Each of A and B permits EE or ZZ at zero, with counts two and four. C permits ZZZZ with count 16 and the three choices of exactly two E among its first three sites with count eight each. Thus the support has $2\cdot2\cdot4=16$ words and there are $6\cdot6\cdot40=1{,}440$ lifts.

| Magnitudes on A, B, C | AB all E | AC all E | BC all E | Full signed states | Full lifts |
|---|---:|---:|---:|---:|---:|
| 128 128 / 130 130 / 129 129 129 131 | 4 | 2 | 6 | 63 | 1,440 |
| 128 128 / 130 130 / 129 129 129 **130** | 4 | 0 | 0 | 63 | 1,440 |
| 2 2 / 3 3 / 2 2 2 3 | 4 | 0 | 0 | 63 | 1,440 |

All three rows have **exactly the same labelled ternary sign vectors**, independently verified in the [graph replay](../../../../validation/check_ring_support_inverse.py). In each row the first two paths force common depth zero. On C the last magnitude is not a multiple of the repeated one, forcing its site to Z. The sign choices at zero are therefore identical. The actual intermediate heights can differ.

With all sites E, the first row has absolute pairwise depths 0, 256 and 260. In the second row C can reach only odd depths, while A and B can reach only even ones. The same argument works at arbitrary scale. Set the repeated magnitudes to $t-1,t+1,t$ and the last to $t+2$ or $t+1$ for any integer $t\ge4$. The first alternative meets A and B separately at $2t-2$ and $2t+2$. A change in just one step with arbitrarily small relative size reverses both of these pair tests without changing a single complete signing.

The third row has the smallest possible maximum positive integer jump on this fixed graph for this table. Feasible two-edge cancellations require the form $(a,a,b,b,c,c,c,d)$. With all jumps at most two, $c=d$ or $(c,d)=(1,2)$ permits cancellation with the forbidden last site. For $(c,d)=(2,1)$ all three paths can reach depth two. Here each of A and B uses either two unit steps or one step of size two, and C can reach two using a single E on one repeated step. That C word is forbidden. In every case the table changes.

## Conversely, every proper deletion can agree

**Theorem.** For $n\ge3$ paths, $L\ge1$ layers and $\varepsilon>0$, there exist two positive integer jump assignments on the same graph with all magnitudes within a factor $1+\varepsilon$ of each other. On **every proper edge subset** all word counts agree. On the full graph the path count tensors have ranks $1$ and $2^L$. Twisting exactly $t$ layers gives rank $2^{L-t}$ while keeping the same proper tables. These are ordinary tensor ranks over the rationals or reals and also the ranks of every nontrivial flattening by paths. Each changed layer needs only one changed magnitude.

For intuition, the shortest unpadded case uses paths $(8,49)$, $(56,1)$ and either $(50,7)$ or $(48,7)$. With all sites E, the first two paths can both reach absolute depth 57. The third path in the first system can reach 57. Its replacement can reach 41 and 55 instead, meeting the other paths individually. The two systems have two and zero full all-E lifts. The argument below guarantees agreement on every smaller observation obtained by deleting edges, including on words with Z.

### One shared digit per path index

Index the paths by $0,\ldots,n-1$ cyclically. First use place values $e_i=7^{hn+i}$ in layer $h$ for $0\le h<L$. On path $i$ use one step of size $|e_i+\delta_i e_{i+1}|$, with successor taken in the same layer, and one step $e_j$ for each other index. All $\delta_i=+1$ except that the last may be $-1$ on a twisted layer. Each signed path depth has digits $x_j\in\{0,\pm1\}$ and satisfies
\[
 x_{i+1}=\delta_i x_i.
\]
The absolute value in the step size can be absorbed by reversing its sign choice. Radix uniqueness makes equality of scalar depths equivalent to equality of all digits, as the difference of two digit strings has coefficients of magnitude at most two.

Each intact path imposes one link per layer on the index cycle. A proper subfamily leaves a forest. Choose a root sign on each component and propagate signs so that changing each digit by its vertex sign converts all retained equations to positive ones. This bijection preserves zero versus nonzero and the two choices at Z. Therefore it preserves every word count.

On the complete cycle all digits in a layer have the same absolute value. A negative product forces zero. A positive product permits zero or one in absolute value. Thus each positive layer has two visible choices, all Z with $2^{n(n-1)}$ lifts or all E with two. Different layers multiply. The nonzero entries of the path tensor are diagonal, one for each permitted layer word. A flattening across any nonempty proper path cut has a diagonal submatrix of that order. The individual entries supply a matching sum of rank-one tensors. The same proof works for nonnegative rank. Reducing lift counts modulo two would lose the signal.

### Removing just one edge

A broken path leaves only trees attached at one pole or free tree components. If $b$ edges remain on the broken paths, they contribute $2^b$ for any prescribed letters. No intact paths means that this factor is the entire answer. Otherwise apply the forest argument to the intact paths and multiply by it. Deleting a step differs from leaving its reading unknown. The equality concerns recalculating on the subgraph, with depths summed out. Neither depth-resolved observations nor projections of globally extendible solutions are assumed equal.

In particular, even separate word-preserving bijections of all the deletion solutions cannot always be chosen compatibly under restriction. Such a choice would transfer a complete all-E solution edge by edge. Every cycle is present in a proper two-path subgraph. Those edge signs would close every cycle in the twisted system, a contradiction.

### Arbitrarily close positive magnitudes

Use $2n$ places per layer, indexed by $x_i,y_i$. Write $U=3^{2nL}$ and $W_j=KU+3^j$ for the corresponding global digit indices $0\le j<2nL$. On path $i$ use one step
\[
 W_{x_i}+\delta_i(W_{x_{i+1}}-W_{y_i})
\]
and one singleton step for each of the $2n-3$ other places. The indices denote distinct digits. All weights lie between $(K-1)U$ and $(K+1)U$. Take any integer $K>1+2/\varepsilon$.

Equality of path depths modulo $U$ gives equality of their ternary digits because each low part lies between $-(U-1)/2$ and $(U-1)/2$. Conversely equal digits imply equal full depths, including the common offset contribution. The bundled step imposes $x_{i+1}=\delta_i x_i$ and $y_i=-x_{i+1}$. Each $y_i$ is a leaf. It adds no cycle. If its path is omitted it is free. Otherwise its sign is determined by its neighbor. The same switching and counting argument applies. An all-Z layer now contributes $2^{2n(n-1)}$. With $K=256$ the ratio is below 1.01.

**Precision cost.** Each path has $s=2(n-1)L$ jumps and no nonempty signed zero sum. Otherwise take all other paths Z to create a forbidden global word. All subset sums on one path are therefore different. If its integer magnitudes have spread $\Delta$, the $k$-element sums for $k=\lfloor s/2\rfloor$ require $k\Delta+1\ge\binom{s}{k}$. At relative spread at most $\varepsilon\le1$ this requires $\Omega(s+\log(1/\varepsilon))$ bits for the largest magnitude, matching the construction up to constant factors. For real weights, two such sums differ by at most $k\Delta/(\binom{s}{k}-1)$. After canceling shared terms, a change of one remaining weight by that gap creates a zero sum. The exact examples become sensitive to measurement error as the paths grow.

## Evidence and limitations

[Lean](../../../../TetraStereo/Combinatorics/UniversalDepthTwist.lean) checks the switching theorem for arbitrary invariant weights, the full fixed-point condition and the rational rank of the uniform visible block for the all-positive and all-twisted cases. Its parameter for the chain counts the non-seam links, one less than the number of paths here. In the narrow construction sum over free leaves inside the visible weight. A free nonzero leaf contributes two signs. Handle zero intact paths separately as above. Scalar coding, the passage from digit constraints to edges, partial twists, bit bounds and the full tensor interpretation are written proofs.

The [replay](../../../../validation/check_ring_depth_twist.py) compares 162 proper path tables including 14 empty cases, checks 23 full tables and applies the independent original graph solver to all $3^6=729$ combinations of E, Z and deletion in the six-step example. It also checks the original eight-site rank-one factorization. Run with Python 3.11 or newer.

~~~sh
python3 -B validation/check_ring_depth_twist.py
python3 -B validation/check_ring_support_inverse.py
~~~

[Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) prompted the question of what a shared index costs after restricting its permitted inputs. The argument here uses elementary sign switching and diagonal matrix rank. It imports no arithmetic lower bound. The model describes exact jumps in a fixed projection. There is no assertion of a stable molecule, universal three-dimensional chemistry or historical priority.
