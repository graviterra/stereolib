# The same distance apart, with different numbers of hydrogen assignments

[Geometry studies](../) · [Download the ZIP](../../packages/universal-modes.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalModeResults.lean)

In one ideal 72-carbon cycle, the 4,096 choices of twelve lift signs fall into **2,048 classes up to reversal of every sign**. At each fixed graph radius of at least three, every two different classes have the same minimum worst discrepancy, even when the hydrogens on each carbon can exchange labels. At radius eight, two comparisons with the same optimal squared-distance error can have 68,719,476,736 and 512,000,000,000 optimal assignments.

These are exact finite computations for two prescribed frames at a time. They use the ideal tetrahedral construction with C–C and C–H lengths of 1.54 and 1.09 Å. Carbon labels stay fixed. Energies, steric feasibility and physical population of the frames are outside this calculation.

## Experiment and result

Index the carbons cyclically from 0 to 71. The two hydrogens at $i$ have labels $72+2i$ and $73+2i$. Bit $j$ of a word $w$ reverses the height of carbon $6j+5$ from positive to negative. For each ordered pair $w,v$, write $d=w\oplus v$. A mask $x$ exchanges the two hydrogens at $i$ in the second frame when $x_i=1$.

For radius $r$ include every atom pair at most $r$ bonds apart. Minimize the largest absolute error of the selected lengths over all $2^{72}$ masks. Repeat separately with squared lengths. A constant $d$ gives zero under both metrics by identity or reflection. For every nonconstant $d$ the optima are as follows, truncated down at twelve decimal places.

| Radius | Length error in Å | Squared-length error in Å² |
|---|---|---|
| 2 | 0 | 0 |
| 3 | 0.571012327312 | 3.168266666666 |
| 4 | 0.574265962747 | 3.650907718588 |
| 5–6 | 0.723511706730 | 6.239417345297 |
| 7 | 0.723511706730 | 7.189905188570 |
| 8–38 | 0.774821004306 | 12.287579583622 |

There are no additional pairs beyond radius 38. For nonconstant $d$, every ordinary length test at radius three or larger has the **same 4,096 minimizing masks**. These also minimize every squared-length test.

* In block $B_j$ comprising sites $6j+3$ through $6j+7$ modulo 72, put $x_i=d_j$.
* At each of the twelve intervening midpoints $6j+2$, choose either bit independently.

For constant $d$ the unique joint minimizer has every bit equal to that constant. At radius two alone all masks work because only fixed lengths and angles enter.

## Why a local check determines the global optimum

Let $R$ negate the height coordinate. In a five-site block, reversing the lift reflects every atom by $R$ and exchanges both hydrogen labels at each carbon. This follows from the orientation reversal of the cross product in the ideal hydrogen construction. A midpoint has planar carbon neighbors and its hydrogen exchange alone acts by $R$. The program checks the twelve single-lift changes and the rotation by one cell. These checks suffice for every word because the three carbons determining a hydrogen position contain at most one lift.

With a proposed minimizing mask, each group undergoes only a reflection or identity. Reindex both frames by the hydrogen exchanges of the first word. This preserves the observed pairs. For every pair $p,q$ of atoms of the all-positive frame from different groups, the error is either zero or the difference between the readings on $(p,q)$ and $(p,Rq)$. Maximizing these reflection gaps supplies simultaneous upper bounds.

For a matching lower bound choose any neighboring blocks with different bits of $d$. Every nonconstant cyclic $d$ has such a boundary. Rotate the boundary to blocks 0 and 1. The 33 atoms at sites 3 through 13 depend on only two lift bits per frame. For each of the 16 ordered local comparisons the replay checks every one of the 2,048 local masks using a bit set for each reading. On the eight comparisons with a change in $d$, no mask improves strictly on the upper bound. This establishes equality. The calculation checks radii 2 through 8 and 38. Monotonicity gives the intervening optima.

For every ordinary radius tested from three onward, only the stated two local masks meet the bound on each of the 16 templates. Applying these restrictions around the cycle forces all five sites of each block. Radius eight alone already forces them throughout the final plateau. The zero-error check on constant-change templates also fixes the midpoint when $d$ is constant globally.

## The extra assignments for squared lengths

Radii three and four give the same masks as ordinary lengths. At radii five through seven and nine through 38, the exact count for nonconstant $d$ is $2^{36}$. Only the lift and its immediate neighbors must use $d_j$. Each remaining site may exchange independently. These sites have planar carbon neighbors, so the same reflection bound works after treating each as its own group. The template checks force the three prescribed bits at radii five through seven. At radius nine they do so after combining adjacent templates. The unchanged bound through 38 preserves both conclusions.

At radius eight, for nonconstant $d$, neighboring templates force $x_{6j+4}=x_{6j+6}=d_j$. Set $z_j=x_{6j+5}\oplus d_j$. For the interval between lifts $j$ and $j+1$, fix $z_j,z_{j+1}$ as row and column indices. Count the permitted assignments of the three intervening free sites $6j+7,6j+8,6j+9$. The replay checks that the two outer bits in the template have no effect after imposing the forced bits. Enumeration gives the matrices

$$
M_j=\begin{cases}
\begin{pmatrix}8&0\\0&0\end{pmatrix} & d_j\ne d_{j+1},\\
\begin{pmatrix}8&4\\4&2\end{pmatrix} & d_j=d_{j+1},\ w_j=w_{j+1},\\
\begin{pmatrix}8&4\\4&0\end{pmatrix} & d_j=d_{j+1},\ w_j\ne w_{j+1}.
\end{cases}
$$

Every radius-eight reading involving a hydrogen at a lift lies inside some template. All other readings satisfy the wider reflection bound. Consequently the number of assignments is exactly $\operatorname{tr}(M_0\cdots M_{11})$, summing over the shared cyclic states $z_j$. This is a count of label assignments between two frames.

The all-zero state path contributes $8^{12}$. Alternating changes attain this minimum. For the maximum, denote the first matrix by $P$ and the second by $A$. Replacing the third by $A$ can only increase the count. There are at least two $P$ factors. Replacing all but two by $A$ can also only increase it. Since $A^2=10A$, the two remaining $P$ factors give the largest trace when adjacent. A single flip from the zero word attains $8^3\,10^9=512{,}000{,}000{,}000$.

## Consistent labels across all frames

The joint minimizers can also compose exactly. Fix a mask $g(w)$ relative to the zero word. On $B_j$ use $w_j$. At each midpoint choose a Boolean function of $w$ that vanishes at zero and changes value under global complementation. Then $g(w)\oplus g(v)$ is a joint minimizer for every comparison, and consecutive transports compose by cancellation. Conversely any composing family has this form by taking transports from the zero word. Each midpoint has one independent bit for each complementary pair of words except the pair containing zero. Hence there are $2^{12(2048-1)}$ such families. This is a consequence of the joint mask characterization.

## Exact replay

Run `python3 -B tools/ring_ideal_exchange_audit.py` from the repository root. The [source](../../../../tools/ring_ideal_exchange_audit.py) uses the real tower $\sqrt2,\sqrt3,H$ with $H=69h>0$ for the normalized lift height and

$$
H^2=-10731+8604\sqrt2-6816\sqrt3+4764\sqrt6.
$$

The numerator for the lateral displacement is $69y=-66+42\sqrt2-30\sqrt3+17\sqrt6$. The program verifies the angle and unit-length equations directly. Each coordinate has denominator $D=15{,}235{,}200$. For reported squared numerators $a,b$, the exact error is $|\sqrt a-\sqrt b|/D$ or $|a-b|/D^2$ in the corresponding metric. Signs are determined by comparing squared magnitudes only when the two terms have opposite signs. The length comparison likewise checks signs before squaring. This is a finite arithmetic replay in Python. Rounded XYZ exports define a different input and can change the set of minimizers.
