# Arithmetic at one center, read on connected rings

[Geometry studies](../) · [Download the ZIP](../../packages/universal-design.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalDesignResults.lean)

[Compiler](../../../../tools/ring_angle_circuit.py) · [Exact replay](../../../../validation/check_ring_angle_circuit.py) · [Local ray lemmas](../../../../TetraStereo/Combinatorics/UniversalDesignRays.lean) · [Geometric semantics](../../../../TetraStereo/Combinatorics/UniversalStereo.lean)

Three eight-membered rings can report exactly **EEZ, EZE, ZEE and ZZZ**. Every pair of readings is unrestricted. The third is determined by the first two. The rings report a multiplication constraint imposed by additional sites and dot products at one shared center. The ring bonds alone do not impose parity.

## What the construction proves

Take a finite acyclic real arithmetic circuit with independent inputs, constants $0,1,-1$, addition and multiplication. Require any conjunction of tests $t=0$, $t>0$, $t\ge0$, $t<0$ and $t\le0$ on its wires. An optional readout requires $t^2=1$ and may prescribe either E or Z.

**Theorem.** Modulo translations and proper rotations, the geometric realizations of the compiled constraints are semialgebraically homeomorphic to the satisfying input tuples. Every such tuple has one lift in the specified frame, with all pairs of distinct sites at least one unit apart. Without readouts the construction uses only distances to one center, dot products at that center and one positive handedness test. With readouts the sites incident to bonds form one connected graph of maximum degree at most three.

This is a universality result for a geometric **design language**. [Mnëv’s work on universality for stratifications](https://www.pdmi.ras.ru/~mnev/MnevUnivStrat.pdf#page=6) relates semialgebraic partitions to rank-three oriented matroid data up to stabilization. [Kapovich and Millson](https://arxiv.org/abs/math/9803150) realize polynomial maps and real algebraic sets using planar linkages. Here the allowed dot products make it possible to exhibit and invert each arithmetic operation directly. The construction uses auxiliary sites, exact equalities and an unbounded number of constraints at the center. These hypotheses matter when comparing it to linkage or molecular problems.

## One real number per direction

Fix $O=0$. Three mutually perpendicular rays of lengths $1,2,3$ with positive ordered determinant give the unique frame $A=e_1,B=2e_2,C=3e_3$ after a proper rigid motion. A point $(a,b,c)$ can be pinned by setting its dot products with $A,B,C$ to $a,2b,3c$. Pin

$$
 I=(1,-1,0),\quad J=(1,1,0),\quad K=(1,0,-1),\quad U=(0,1,-1).
$$

In the following table a triple denotes a **positive** multiple. Assign each new site its own successive integer radius starting at four. A direction $v$ at radius $r$ therefore means exactly $rv/\|v\|$. Dot signs and zero tests survive the normalization.

| Site | Direction | Positive coordinate | Perpendicular to |
|---|---|---|---|
| $X_t$ | $(t,1,0)$ | $y$ | $C$ |
| $L_t$ | $(1,-t,0)$ | $x$ | $X_t,C$ |
| $N_t$ | $(t,1,t)$ | $y$ | $L_t,K$ |
| $M_t$ | $(0,-t,1)$ | $z$ | $A,N_t$ |
| $D_t$ | $(t,1,1)$ | $y$ | $L_t,U$ |
| $P_t$ | $(1,0,-t)$ | $x$ | $B,D_t$ |
| $H_t$ | $(0,1,t)$ | $y$ | $A,M_t$ |

The first row decodes $t=x/y$ from a site $(x,y,0)$ because $y>0$. In each later row divide by the indicated positive coordinate. The two perpendicularities then fix the remaining entries by substitution, even at $t=0$. For example $D_t$ has $x=t y$ and $z=y$, so $P_t$ has $y=0$ and $z=-t x$. This explains the separate roles of $D_t$ and $N_t$.

Use $X_t\perp A,I,J$ **respectively** for the three constants $0,1,-1$. Every sign test on $t$ is the same test on $X_t\cdot A$. For operands $x,y$ and output $z$, introduce the indicated positive directions using the same rule.

| Operation | Auxiliary | Positive coordinate | Perpendicular to | Final equation |
|---|---|---|---|---|
| Addition | $V=(x,1,y)$ | $y$ | $L_x,M_y$ | |
| | $W=(1,-z,1)$ | $x$ | $K,X_z$ | $V\perp W$ |
| Multiplication | $Q=(y,-z,1)$ | $z$ | $P_y,H_z$ | $X_x\perp Q$ |
| Binary reading | $S=(t,-1,1)$ | $z$ | $P_t,(0,1,1)$ | $X_t\perp S$ |

Pin the last row’s extra normal once when needed. The final dot products before normalization are $x+y-z$, $xy-z$ and $t^2-1$. Thus the equations are necessary and sufficient. Induction in circuit order fixes every site once the inputs are given. Conversely, decoding every $X$ from any realization recovers a satisfying evaluation. Radii distinguish all variable sites, and the pinned normals are distinct points of radius $\sqrt2$. The construction and its inverse use continuous semialgebraic operations with nonzero denominators. Fixing the frame selects one representative continuously.

## A connected E/Z readout

Use exact terminating decimals in the following coordinates. Let $r$ be the largest assigned radius. For readout $i$ starting at zero, put $Y=r+10+10.40i$ and $d=1.20$. The table gives offsets from $(0,Y,d)$ in cyclic order.

| Site | $x$ | $y-Y$ | $z-d$ |
|---|---:|---:|---:|
| Left ligand $L$ | $d$ | −3.14 | 0 |
| Alkene $a$ | 0 | −2.24 | 0 |
| Alkene $b$ | 0 | −0.90 | 0 |
| Right ligand $R$ | $dt$ | 0 | 0 |
| $h_3$ | 0 | 0 | 0.90 |
| $h_2$ | 0.20 | −0.82 | 2.14 |
| $h_1$ | 0.20 | −2.32 | 2.14 |
| $h_0$ | 0 | −3.14 | 0.90 |

Pin all entries except $R_x$. The equation $R\perp P_t$ at $O$ forces $R_x=tR_z=dt$. The central bond is $1.34$ and the other seven are $1.50$ since $t^2=1$, $1.20^2+0.90^2=2.25$ and $0.20^2+0.82^2+1.24^2=2.25$. Both alkene bend cosines are $-3/5$. With $u=b-a$ the four sites are planar and

$$
 [u\times(L-a)]\cdot[u\times(R-b)]=1.34^2\,d^2 t .
$$

Thus $+1$ reads Z and $-1$ reads E for the supplied ligands. A free reading adds no disjunction. Either orientation follows from the binary equation. A fixed reading adds one alkene constraint.

The planar arc increases strictly in $y$. The return path is above its plane except at its endpoints. Its interior three edges decrease strictly in $y$ and its two end edges occupy the extreme $y$ levels. Each loop is simple. All loops lie beyond the arithmetic sites in disjoint slabs. From $h_3$ to the next $h_0$, pin four intermediate points by the cumulative increments

$$
 (0,1.44,0.42),\ (0,1.44,-0.42),\ (0,1.50,0),\
 (0,1.44,-0.42),\ (0,1.44,0.42).
$$

Each length is $1.50$. The net advance is $7.26=10.40-3.14$ at unchanged height. Strict increase in $y$ puts every interior point of the link in the empty slab gap. No nonincident bonds intersect. Only link endpoints acquire degree three.

**Uniform site separation.** The fixed frame and normal sites have distinct integer coordinates and norms at most three. Every variable ray has a different integer radius at least four, so the reverse triangle inequality separates these sites by at least one. The first loop starts $6.86$ units beyond the largest arithmetic radius in $y$. Each link advances at least $1.44$ per step in $y$. Within a loop, sites at equal height are at least $1.34$ apart by the table. Different heights differ by at least $1.24$ except for the first two layers. Between those layers the horizontal coordinates differ by $1.20$ in $x$ or by at least $0.90$ in $y$, giving distance at least $0.90\sqrt2$. Thus the unit bound holds even for arbitrarily large inputs. This completes the theorem. Strict dot signs need not have a uniform margin.

## From semialgebraic predicates to a decision problem

Any finite Boolean combination of polynomial sign conditions over the rationals can be reduced to the circuit input by the following construction. Clear positive denominators. Build integer coefficients by binary doubling and addition, and powers by repeated squaring. For each tested polynomial $p$, add three input bits $b_+,b_0,b_-$ by requiring

$$
 b_i^2=b_i,\quad b_++b_0+b_-=1,\quad b_0p=0,\quad
 b_+p+1-b_+>0,\quad -b_-p+1-b_->0.
$$

Exactly one bit is one and it must match the sign of $p$. Use $ab$ for AND and $1-a$ for NOT, and require the final bit to be one. Each equation can be tested by subtracting its right side. These extra inputs are unique given the original tuple. The resulting bijection is semialgebraic and continuous on each sign stratum. The bit functions may jump across strata, so the global homeomorphism above applies to the expanded circuit input space.

This is a polynomial-size reduction of existential real feasibility to one-center constraints. In the other direction, coordinates give existential real variables. Squared distances, dot products, determinant signs and pairwise distinctness are polynomial conditions. Positive lengths for bend denominators can be introduced by equations for their squares. Planarity and the signed cross-product test handle the readouts. Thus feasibility for this fragment is $\exists\mathbb R$-complete. The reduction already works without any rings. Appending a free readout of the constant $1$ leaves feasibility unchanged. The compiler accepts the arithmetic circuit after the Boolean reduction. It does not parse quantified formulas or solve for the inputs.

## Counts and replay

Write $G$ for the number of gates including input gates, $C_0$ for constant gates, $A_0$ for additions, $M$ for products, $T$ for tests, $R$ for readouts and $F$ for prescribed letters. Put $b=[R>0]$ and $k=\max(R-1,0)$. The emitted counts are

$$
\begin{aligned}
 \text{sites}&=8+b+7G+2A_0+M+9R+4k,\\
 \text{rows}&=19+3b+27G+C_0+9A_0+5M+T+39R+F+17k.
\end{aligned}
$$

Each wire has one three-row direction and six four-row directions. Each readout adds five rows for its binary test, 24 coordinate conditions, eight bonds and two bends. Each link adds twelve coordinate conditions and five bonds. The counts omit the global distinctness condition built into realization.

~~~sh
echo '{"gates":[["var"],["var"],["*",0,1]],"readouts":[[0,null],[1,null],[2,null]]}' \
  | python3 -B tools/ring_angle_circuit.py --lift '[-1,1]'
python3 -B validation/check_ring_angle_circuit.py
~~~

The first command emits 66 sites and 259 rows, consisting of 190 dot products, 34 bonds, 28 radii, six bends and one hand. The supplied inputs give EZE. The bond graph has 32 vertices, including four of degree three. Its three cycles read $x,y,xy$, so exactly an even number of E letters occurs.

The [replay](../../../../validation/check_ring_angle_circuit.py) checks the four free readings and all 32 combinations of an input sign pair and a requested word. It checks unit separation for all 2,145 site pairs and tests all 521 nonincident bond pairs in each accepted three-ring lift. It also samples a quarter circle with one open end and a cubic equation. Direction vectors and squared scales are rational for rational inputs. Comparing $q|q|$ preserves signs and avoids rounding square roots. The optional lift is a candidate, which can violate a request. For large intermediates omit the lift option to generate the constraints without numerical evaluation.

[UniversalDesignRays.lean](../../../../TetraStereo/Combinatorics/UniversalDesignRays.lean) contains local direction and arithmetic lemmas. The circuit induction, Boolean reduction, connected embedding and counts above are written arguments. The Python replay tests examples. This model leaves CIP priorities, the chemistry of the auxiliary sites, return-path bend preferences, steric clearance and energetic stability outside its scope.
