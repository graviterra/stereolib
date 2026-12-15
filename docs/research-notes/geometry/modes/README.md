# When can every avoidable bond crossing be avoided at once?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-modes.zip) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalModeResults.lean)

Two ideal rings share all 1,656,360 unordered triangle shapes, including hydrogens. Only one is chiral. The triangle census is an exact finite computation for fixed point sets. The Lean results state the geometric and counting hypotheses separately.

**Companion notes**

- [Every triangle agrees, but only one ring is chiral](ring-triangles.md)
- [The same distance apart, with different numbers of hydrogen assignments](universal-gauge-ideal.md)

## Which twelve-cell rings are indistinguishable?

Encode the two lift choices at each of twelve cells by a twelve-bit integer. Count disagreements between cells one step apart, then two steps apart, up to six. The six counts are the **lag profile**. Rotation, reading backwards and flipping all signs at once are allowed. Choose the least integer among these readings.

[Lean · lift classes](../../../../TetraStereo/Combinatorics/UniversalModeLiftClasses.lean) checks every one of the 4,096 inputs. The theorem `census` gives **122 representatives and 118 different profiles**. The theorem `all_ties` gives the complete ambiguity for any two input words. Equal profiles imply either the same representative or one of these four unordered pairs.

| First | Second |
|---:|---:|
| 83 | 139 |
| 107 | 151 |
| 179 | 295 |
| 283 | 313 |

The theorem concerns the binary model. The [coordinate calculation](ring-triangles.md) relates its counts to ideal C₇₂H₁₄₄ rings. For example, the squared distance between the two lifted carbons in opposite lift states at separation d occurs only in that distance template, once per cell pair. Counting these six exact distances yields the six disagreements after doubling the antipodal count. Loss of atom indices makes all four pairs indistinguishable even in the pooled triangle inventory.

The new Lean sources are in the repository, outside the earlier ZIP. Use the [bounded build instructions](../../../../BUILDING.md) with the endpoint `TetraStereo.Combinatorics.UniversalModeLiftClasses`. Each source includes its own kernel checks.

## Original study

TetraStereo research note · 15 December 2026

[Lean results](../../../../TetraStereo/Combinatorics/UniversalModeResults.lean) · [Exact examples](../../../../tools/ring_mode_audit.py) · [What triangles miss](ring-triangles.md) · [Reproduction package](replay.md)

Consider a polygon of unknown shape. For each cyclic separation $k$, we know the mean squared distance $d_k$ across that separation. Three nearly identical reports give three different answers.

| Six entries in cyclic order | Minimum dimension of the complete averaged table | Can a simple spatial ring give the means? |
|---|---:|---|
| $0,3.99,3,1,3,3.99$ | 5 | Yes |
| $0,4,3,1,3,4$ | 3 | No. All three pairs of opposite edges share their respective midpoints |
| $0,4.01,3,1,3,4.01$ | None | No such means in any dimension |

The first row illustrates the distinction between a complete distance table and a collection of averages. The second shows why a dimension test alone misses an obstruction. The ring can have arbitrary size. Individual lengths and angles may vary.

## One common placement

**Theorem.** Let $I$ be a finite label set. Measure a finite family of linear functions of the Gram matrix of a placement $p$ in a real inner product space,

\[
 E_j(p)=\sum_{i,k} L_j(i,k)\langle p_i,p_k\rangle .
\]

Suppose the real symmetric matrices $L_j$ commute pairwise. Require the vector of readings to lie in a convex set $S$. If any placement is feasible, a single feasible placement in three dimensions avoids **every affine equality on at most four sites that can be avoided in any feasible placement**. The inequality here means that a specified linear combination of three displacements from one site is nonzero. There can be infinitely many requested combinations.

For a graph, prescribe disjoint closed segments by listing endpoint quadruples. Include vertices as degenerate segments when needed. If the readings are feasible but no injective drawing respects this list, there must be a fixed pair of coincident labels, or a fixed quadruple and fixed parameters $s,t\in[0,1]$ that collide in every feasible placement, in every dimension. It is enough for each individual collision to be avoidable somewhere. [Common placement and obstruction proofs](../../../../TetraStereo/Combinatorics/UniversalModeGluing.lean)

The convexity assumption is on the accepted **readings**. A single exact report, missing entries, intervals and coupled convex uncertainties are allowed. Distance sums use graph Laplacians. The result places no restriction on the incidence graph used to request separations. It places a substantial restriction on the matrices used to measure that graph. For example, measuring two individual edges sharing just one endpoint generally gives noncommuting matrices.

## Proof and finite directions

[Simultaneously diagonalize](../../../../TetraStereo/Combinatorics/UniversalModeSpectrum.lean) the matrices as $U\operatorname{diag}(w_j)U^\mathsf T$ with $U$ orthogonal. Write $v_m=\sum_i U_{im}p_i$. Then $E_j=\sum_m w_{jm}x_m$, where $x_m=\|v_m\|^2$. Conversely any such nonnegative powers are realized by
\[
 y_i=\sum_m U_{im}\sqrt{x_m}\,u_m
\]
with arbitrary unit directions $u_m$. The energy identity follows from orthogonality. [Power calculation](../../../../TetraStereo/Combinatorics/UniversalModePower.lean)

A midpoint of feasible power vectors retains their union of positive coordinates. Take one feasible vector with maximal support. Let $f_i$ be row $i$ of $U$ with column $m$ multiplied by $\sqrt{x_m}$. Any affine combination vanishing on these features vanishes on the original placement of every feasible solution, since every coefficient on every active column must vanish separately.

The remaining issue is to project the features to three dimensions without creating new dependencies on any of the requested quadruples. For each quadruple form the map $W$ from three coefficients to the combination of its three feature differences. Choose a linear $G$ with $WGW=W$. For a map $P$ with columns $u_m$, use the determinant
\[
 \det(1-GW+PW).
\]
It is one at $P=G$. When nonzero it gives $\ker(PW)=\ker W$. Indeed if $PWv=0$, the tested matrix kills $GWv$. Invertibility gives $GWv=0$ and hence $Wv=0$. This works even for dependent or zero differences. [Inner inverse argument](../../../../TetraStereo/Combinatorics/UniversalModeProjectionInner.lean)

Each determinant is affine in one column at a time because varying that column makes a rank-one change. Restrict that column to the unit curve
\[
 u(t)=\frac{(2t,\,2t^2,\,1-t^2-t^4)}{1+t^2+t^4}.
\]
A nonzero affine functional becomes a nonzero polynomial of degree at most four after clearing the denominator. At each step keep every determinant nonzero as a function of the remaining free columns. For each determinant fix any witnessing completion for this step. At most four values spoil that witness. For $q$ quadruples, the integers $0$ through $4q$ suffice at each step. Take all ordered quadruples for $q=|I|^4$. [Finite projection](../../../../TetraStereo/Combinatorics/UniversalModeProjection.lean) · [Transfer](../../../../TetraStereo/Combinatorics/UniversalModeReduction.lean)

In particular, for polyhedral $S$ and a supplied exact simultaneous diagonalization, one base feasibility query and one positive-power query per column suffice. Test the rows of $U$ with the inactive columns zeroed. Positive column scaling leaves their affine dependencies unchanged. [Support criterion](../../../../TetraStereo/Combinatorics/UniversalModeGluingSupport.lean). This proof gives neither a runtime for spectral decomposition and linear programming nor a bit bound for coordinates.

## From averages to an exact ring decision

Index the vertices by $\mathbb Z/n$, $n\ge3$, and put
\[
 d_k=\frac1n\sum_i\|p_i-p_{i+k}\|^2,\qquad D_{ij}=d_{j-i}.
\]
The same construction works for any finite abelian group of labels. A shift and its inverse give the symmetric commuting matrices $2I-T_k-T_{-k}$. Stack all translations of a placement, divided by $\sqrt n$. This [lift](../../../../TetraStereo/Combinatorics/UniversalModeOrbit.lean) has exactly table $D$. Its zero-shift component recovers the original up to scale. Any collision in the lift must therefore occur in the original. Conversely the theorem projects an embedding with table $D$ to a spatial embedding with the required averages.

1. Require $d_0=0$ and $d_k>0$ for every nonzero lag. Check that $G_{ij}=(d_i+d_j-d_{j-i})/2$ is symmetric positive semidefinite. This is [Schoenberg’s distance criterion](https://www.math.ucdavis.edu/~saito/data/high-dimensions/schoenberg-frechet.pdf) anchored at zero. Do not impose a rank cap. [Lean also counts the minimum dimension for the table itself](../../../../TetraStereo/Combinatorics/UniversalModeGramRank.lean).
2. At every nonincident offset $k\notin\{0,1,-1\}$ require
\[
 \boxed{d_1\le d_k\quad\text{or}\quad(d_1-d_k)^2<d_{k+1}d_{k-1}.}
\]
These tests are necessary and sufficient. One can always choose the accepted polygon with no three vertices collinear. In the table model the sum of squared distances from a vertex to all vertices is constant, while on any nonconstant segment that function is strictly convex. [Vertex test](../../../../TetraStereo/Combinatorics/UniversalModeSphere.lean) · [Decision theorem](../../../../TetraStereo/Combinatorics/UniversalModeRing.lean)

To see the second test, write $x_i(s)=(1-s)p_i+sp_{i+1}$ and set $m=d_k$, $a=d_{k+1}$, $b=d_{k-1}$, $h=d_1$. The mean of $\|x_i(s)-x_{i+k}(t)\|^2$ over $i$ is
\[
 ((1-s)(1-t)+st)m+(1-s)ta+s(1-t)b-[s(1-s)+t(1-t)]h.
\]
In the lift this is a single squared gap. In any placement its vanishing forces every translate to meet at those parameters. Its minimum also bounds the closest squared approach **from above**. The expression is convex and unchanged under $(s,t)\mapsto(1-t,1-s)$. Averaging the two arguments puts a minimizer on $t=1-s$. The polynomial there is $a(1-s)^2+bs^2-2(h-m)s(1-s)$. For $h>m$, substituting $s=a/(a+h-m)$ and completing a square give the stated strict test. [Gap identity](../../../../TetraStereo/Combinatorics/UniversalModeGap.lean) · [Discriminant](../../../../TetraStereo/Combinatorics/UniversalModeDiscriminant.lean)

## Why rational readings single out opposite edges

The following sharpening is a mathematical argument outside Lean. Assume the first test passes and all readings are rational. A forced intersection is possible only when $n$ is twice an odd number and $k=n/2$. Then it occurs exactly when $d_1=d_k+d_{k-1}$.

Center the complete table model. Its Gram matrix has entries $(\bar d-d_{j-i})/2$, where $\bar d$ is the mean of the profile. The characters diagonalize this circulant matrix. Pairing conjugate frequencies gives planar regular polygon components, possibly traversed in star order, plus a possible alternating line. A character is active when its eigenvalue is positive. Since the entries are rational, vanishing at one primitive root of order $r$ implies vanishing at all its conjugates by [cyclotomic irreducibility](https://crypto.stanford.edu/pbc/notes/numberfield/cyclo.html). Thus any active order $r\ge3$ includes the ordinary regular $r$-gon with step one.

A crossing is interior by the vertex test. In each ordinary regular polygon the two open edges must coincide. Hence $r\mid k$ and $s=t$. At least one such order occurs since a line of order two alone repeats vertices. The least common multiple of all active orders is $n$ by injectivity. Consequently the order-two line must occur, $k$ must be odd, and $n\mid2k$. This forces $k=n/2$. The alternating line reverses direction there, so $s=t=1/2$. Substitution gives the equality above, including sufficiency. Irrational data need not obey this restriction. Traversing the regular pentagram with squared chords $(5+\sqrt5)/2,(5-\sqrt5)/2$ gives a forced nonmidpoint crossing.

## What the runtime covers

The [rational Gram elimination](../../../../TetraStereo/Combinatorics/UniversalModeGramMeter.lean) checks zero pivots, negative pivots and symmetry. The following are exact costs in the project's eager, indexed, fixed-arity rational RAM model. They count neither bit operations nor host-language timing.

| Input after the profile | Cost |
|---|---|
| One polygon | $3n^3+10n^2+39n+17$ |
| [List of $r$ forbidden segment pairs](../../../../TetraStereo/Combinatorics/UniversalModeMeter.lean) | $3n^3+10n^2+19n+2044r+13$ |
| [Any incidence graph of $m$ listed edges](../../../../TetraStereo/Combinatorics/UniversalModeGraph.lean) | $3n^3+10n^2+23n+2m+20+1+(n+m)(2+2052(n+m))$ |

The graph routine rejects loops and treats repeated or reversed copies as the same edge. It includes isolated vertices in the intersection checks. One profile may be feasible even on the complete graph of five sites with every nonzero mean equal to one. Requiring every individual edge to have that length would force a four-dimensional simplex.

The [Python replay](../../../../tools/ring_mode_audit.py) independently uses a centered Gram matrix. Two twelve-carbon skeletons with exact tetrahedral bends have the same rank-eleven profile and different lag-four histograms. The synthetic comparison omits hydrogens. In four saved RDKit controls, a rational orthogonal transformation of one coordinate series preserves the means exactly and alters the bonds. For the MMFF94 chair seed, a range near 1.52634 Å spreads to 1.51575–1.53664 Å. These are illustrative transformations of the recorded coordinates. The transformed poses have not been energy minimized. Positive steric clearance, torsion signs, knot class, physical stability and IUPAC priorities require further information.
