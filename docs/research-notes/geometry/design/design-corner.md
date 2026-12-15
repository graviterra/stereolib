# A ring that passes every rational test and fails at one point

[Geometry studies](../) · [Download the ZIP](../../packages/universal-design.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalDesignResults.lean)

**Closed tolerances in a geometric inverse problem** · TetraStereo · 15 December 2026

[General model and inverse algorithm](README.md) · [Geometric construction](design-angles.md) · [Lean entry](../../../../TetraStereo/Combinatorics/UniversalDesignResults.lean) · [Compiler](../../../../tools/ring_design_corner.py) · [Exact replay](../../../../validation/check_ring_design_corner.py)

## 1. The three-length example

Set three independent ordinary lengths $a,b,s$ in the closed cube $[5/4,7/4]^3$. Require a single endocyclic Z reading. All other numerical inputs are rational. **The design admits a drawing at every point of the cube except**
\[
      (a,b,s)=\left(\frac74,\frac54,\frac{5+\sqrt2}{4}\right).
\]
Every rational triple passes. All eight vertices pass. No distribution absolutely continuous with respect to volume will sample the exception with positive probability. These statements all hold simultaneously.

The readout is an eight-membered polygon with a prescribed ligand on each end of a double bond. Additional sites and exact dot products enforce the polynomial relations. The Z sign is fixed. The geometry around the rest of the drawing carries the obstruction. This is a statement about the expressive power of the specified geometric language. It gives no evidence of an isolated instability of a chemical compound.

### A direct proof

Use private reals $w,v$ and let
\[
  h=\tfrac12-a+b,\qquad f_k(s)=(4s-5)^{2^k}-2,\qquad
  (2-2wh)(1-v f_k(s))=0.
\]
For $k=1$ these are the scalar conditions in the example, together with bounds that hold throughout the cube. If $h\ne0$, take $w=1/h$. If $f_k(s)\ne0$, take $v=1/f_k(s)$. If both vanish, the left side is 2 for **all** private choices. In the cube, $h=0$ forces $a=7/4$ and $b=5/4$. Since $4s-5\in[0,2]$, the second equality picks exactly one length. For $k\ge1$ it is
\[
  s_k=\frac{5+\alpha_k}{4},\qquad
  \alpha_k^{2^k}=2,\qquad 1<\alpha_k<2 .
\]
Eisenstein at 2 gives degree $2^k$ for $\alpha_k$. An invertible rational affine change preserves degree. The [degree proof](../../../../TetraStereo/Combinatorics/UniversalDesignDegree.lean) works for every positive exponent. [Hidden.single_hole](../../../../TetraStereo/Combinatorics/UniversalDesignHidden.lean) fixes the failing tuple and its degree. The guarded equation uses only $k$ successive squarings. The emitted example has $808+8k$ sites and $3228+32k$ rows, plus three parameter bindings. The number of sites incident to bonds stays at 14.

### Where does the drawing go?

Along the edge $a=7/4,b=5/4$ the equation forces $v=1/f_k(s)$. Approaching $s_k$ drives $|v|$ to infinity. The site carrying that value stays on a sphere of fixed radius $R$,
\[
       X_v=R(v,1,0)/\sqrt{1+v^2}.
\]
Its dot product with $B=(0,2,0)$ tends to zero. The limiting direction violates the strict orientation condition. This explains how bounded, uniformly separated coordinates can lose feasibility at one length. A positive lower bound on all site separations leaves this effect intact.

There is a precise condition under which this example would be impossible. Suppose every witness can be chosen in a common compact space and the relation on parameters and witnesses is closed. Its projection is closed, by compactness of the witness factor. Feasibility at every rational tuple in this cube would then imply feasibility everywhere. This argument applies to a positive request. A forbidden request complements the projected set and can change its boundary behavior.

## 2. When a tolerance is attained

For a set of successful lengths $S$ and radius $\rho\ge0$, ask whether there exists a center $c$ with
\[
                   c+[-\rho,\rho]^d\ \subseteq S.
\]
All coordinates can move independently. The witness may change with the manufactured tuple. A point outside the specified design domain counts as a failure. Assume an explicit list of requests, a variable number of length parameters and a quantifier-free rational polynomial design domain.

**Theorem.** Deciding this question at $\rho=1/4$ is $\exists\forall\exists\mathbb R$-complete, even for a single required Z reading with the auxiliary constraints above. In the hard family every smaller radius is feasible and every larger one fails. Thus the decision also tests whether a *known* supremum is attained. The reduction can ensure that every rational tuple in the box centered at $(3/2,\ldots,3/2)$ passes, and even that every tuple whose individual coordinates have algebraic degree below a chosen bound passes there.

We use the real hierarchy in the sense of [Schaefer and Štefankovič, *Beyond the Existential Theory of the Reals*](https://arxiv.org/abs/2210.00571). Completeness refers to polynomial-time reductions on finite descriptions. It does not assert strict separation of adjacent classes. We make no priority claim.

**Upper bound.** Choose the center, quantify universally over the actual lengths and all candidate drawings of forbidden words, then existentially choose the drawings for required words. The conclusion inside the box demands the domain, rejects all the forbidden candidates and accepts the chosen positive ones. Outside the box it is vacuous. The spatial conditions have polynomial-size quantifier-free descriptions, including the [segment test](../../../../TetraStereo/Combinatorics/UniversalStereoSegments.lean). This proves the upper bound for fixed radius. An unspecified optimum would require a separate maximality argument.

**Lower bound.** Start with
\[
                     \exists x\ \forall y\ \exists z\ p(x,y,z)=0.
\]
See also [Schaefer and Štefankovič, Proposition 2.1](https://arxiv.org/pdf/2210.00571#page=10). Any quantifier-free matrix can be put in this form by putting it in negation normal form and adding witnesses to the last block. For instance $q>0$ is equivalent to $qu^2=1$ for some $u$, $q\ge0$ to $q=u^2$ and $q\ne0$ to $qu=1$. Combine residuals by sums of squares for conjunctions and by products for disjunctions. Use fresh variables, reuse intermediate gates, and build binary integers by doubling and addition. These operations take polynomial size. Empty tuples are allowed.

Give each $x_i$ a pair of actual lengths $a_i,b_i$ with constraints
\[
           1<a_i,b_i<2,\qquad |a_i-b_i|\le1/2.
\]
Give each $y_j$ one actual length $s_j\in[5/4,7/4]$. Pad either empty block by an unused variable. The $z$ variables are private to a drawing.

A full box of radius $1/4$ forces the two nominal lengths in each pair to agree. Indeed, the largest possible value of $a_i-b_i$ is their center difference plus $1/2$, and the reverse comparison forces the reverse inequality. The common center $c_i$ lies strictly between $5/4$ and $7/4$. Each $s_j$ must be centered at $3/2$. At the simultaneous extreme $a_i-b_i=1/2$ the actual values are $c_i+1/4,c_i-1/4$. **The drawing can read the chosen center exactly from the sum of two perturbed lengths.**

Enforce the polynomial only on this face and only for interior $s_j$. There use the chart
\[
       X(r-1)(2-r)=2r-3,\qquad 1<r<2 .
\]
For $x_i$ use $r=a_i+b_i-3/2=2c_i-3/2$. For $y_j$ use $r=2s_j-3/2$. The chart equals $X=1/(2-r)-1/(r-1)$ and takes every real value once. A successful box therefore supplies a fixed $x$ and a private solution for every $y$. Conversely a winning $x$ gives the pair centers, and its witnesses supply the drawings on the active face. The rest of the box passes automatically. [Corner.sharp](../../../../TetraStereo/Combinatorics/UniversalDesignCorner.lean) checks both directions for an arbitrary last-block relation.

Here is the exact polynomial implementation of the conditional. Put
\[
 H=\sum_i(1-2(a_i-b_i)),\qquad
 D=\prod_j(4s_j-5)(7-4s_j),\qquad G=D(2-wH).
\]
Require $G$ times each chart residual and $G p$ to vanish. All summands in $H$ are nonnegative, so $H=0$ requires simultaneous saturation. Away from saturation set $w=2/H$. Endpoints already give $D=0$. At an active point $G\ne0$ for every $w$. This proves the guard exactly, including equality cases. [Corner.gated_iff and Corner.fixed_radius](../../../../TetraStereo/Combinatorics/UniversalDesignGuard.lean) check the residuals and equivalence in Lean.

With every center at $3/2$, a smaller radius never reaches saturation. A larger radius cannot fit even the single closed interval for a universal length. The limiting radius is always $1/4$. For the constant polynomial 1 with one pair and $m$ universal lengths, the full cube at these centers misses exactly the relative interior of one $m$-dimensional face. Every face of smaller dimension passes in full. The theorem **missing_face** formalizes this statement. At $m=1$ the midpoint of the exceptional edge already refutes a test of all vertices.

## 3. Preserving the decision while removing every rational counterexample

Append one length $s\in[5/4,7/4]$. Multiply only $p$ by $1-v f_k(s)$, with a fresh private $v$. The new length contributes no endpoint factor to $D$. It replaces the padding length when the original universal block was empty.

In every full box the new coordinate must be centered at $3/2$. The slice $s=s_k$ is present, and on it the original test is unchanged. At every other value the private variable erases the polynomial. The chart equations still have solutions on the active face. Thus the projected test off that slice reduces to the original length bounds. This statement concerns the existence of witnesses. It does not identify all private witnesses across the two presentations.

The [transfer proof](../../../../TetraStereo/Combinatorics/UniversalDesignHidden.lean) establishes this box equivalence for any predicate implying the base bounds. Its degree result implies all counterexamples inside the nominal cube require the coordinate $s_k$ of degree $2^k$. The same construction gives a promise version of the lower bound for any prescribed finite degree cutoff. The exceptional slice has zero volume. Even access to all rational tests in the nominal cube plus exact probability one under uniform sampling there leaves the closed-box decision unresolved.

## 4. Reproduction and limits

~~~sh
echo '{"gates":[["const",1]],"x":[],"y":[]}' |
  python3 -B tools/ring_design_corner.py --hide 1 > hidden.json
python3 -B validation/check_ring_design_corner.py
~~~

The replay checks 26 ordinary and 32 hidden rational cases, including a $3\times3\times3$ grid, and reconstructs the exceptional $k=1$ case using exact arithmetic in $\mathbb Q(\sqrt2)$ for directions and squared scales. At the hole a single equality fails at both $v=0$ and $v=17$. Moving $a$ inward by $10^{-60}$ gives a passing candidate. The proof excludes **every** private value at the hole.

The Lean statements cover the box, charts, residuals, guard, degree, single hole and transfer. The polynomial normal form, complexity classification and assembly of the [angular construction](design-angles.md) are written deductions. The Python program emits geometric constraints and candidate drawings. Its serialization has no end-to-end Lean refinement proof. The exact algebra concerns the model as written. Chemical assignment, attainable force fields and experimental identifiability require additional assumptions.
