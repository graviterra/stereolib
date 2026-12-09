# When reversal distinguishes two seven-bond rings

A polygonal figure-eight made from seven straight edges can be moved to its mirror while each labelled vertex keeps its place in the sequence. It cannot be moved to the same polygon traversed backwards with those vertex correspondences. Both statements are theorems of [Jorge Alberto Calvo, *Geometric Knot Spaces and Polygonal Isotopy*](https://doi.org/10.1142/S0218216501000834). They refer to continuous motions in which edge lengths can vary, the number of edges stays fixed, and the polygon remains embedded.

Here we turn Calvo's test into an exact calculation for rational coordinates, including drawings in which four vertices are coplanar. We also give its consequence for patterns of isotope labels. This is a geometric model. It does not establish an energetically accessible conformation of a seven-membered chemical ring or introduce an IUPAC descriptor.

## Reading the component

For vertices in traversal order, let the oriented triangle be $(v_7,v_1,v_2)$. For $j=3,4,5$, let $I_{j,j+1}$ be the signed intersection of the edge from $v_j$ to $v_{j+1}$ with the triangle interior. A crossing in the direction of its right-hand normal counts positively. For $j=3,6$, set

$$
\Theta_j=\operatorname{sign}\big(((v_7-v_1)\times(v_2-v_1))\cdot(v_j-v_1)\big).
$$

The normal in this second expression points oppositely to the normal of the oriented triangle. [Calvo's equations (4) and (5) and Theorem 3](https://arxiv.org/pdf/math/9904037#page=13) give

$$
\Xi=\tfrac12\big[(\Theta_3+\Theta_6)(I_{34}+I_{45}+I_{56})
 +(\Theta_3-\Theta_6)(I_{34}-I_{56})\big].
$$

The two components of the seven-edge figure-eight have $\Xi=+1$ and $-1$. Rotating the starting index or reflecting space preserves the sign. Reversing traversal changes it. Calvo's other three components contain the unknot and the two handed trefoils. The [complete short-ring reader](../../tools/short_ring_motion_name.py) first separates those four classical knot types, then uses [the sign reader](../../tools/heptagon_motion_class.py) only for figure-eights.

## An exact perturbation for exceptional coordinates

Clear denominators by a common positive scale. Verify the input polygon is embedded, allowing collinear consecutive edges that meet only at their common endpoint. Number its vertices from zero and put $u_i=(i,i^2,i^3)$. Move each $p_i$ to $p_i+t u_i$. Each four-vertex signed volume is a cubic in $t$ whose top coefficient is a nonzero Vandermonde determinant. Write its coefficients as $c_k$ and let $c_j$ be the first nonzero one. Choose one integer $D\ge2$ greater than every ratio $\sum_{k>j}|c_k|/|c_j|$ over all 35 cubics.

For $0<t\le 1/D$, the lowest nonzero term strictly dominates the remaining terms after factoring out $t^j$. No four moved vertices are coplanar. A contact between disjoint edges would put their four endpoints in a plane. An overlap of incident edges would make three consecutive vertices collinear, which also forces a coplanar quadruple. Thus the entire path consists of embeddings, including its checked starting point. The endpoint can be rescaled positively to the integer tuple $Dp_i+u_i$. This gives the original component's sign without an arbitrary numerical tolerance.

The [focused replay](../../validation/ring-chronology/check_heptagon_motion_class.py) starts with the figure-eight in [Yoshihisa Sato, *The Geometric Shapes of Polygonal Knots*, Figure 2.1](https://petit.lib.yamaguchi-u.ac.jp/6699/files/163535#page=3). A second fixture puts $v_3$ exactly at the centroid of the test triangle. For both, a Jones-polynomial check identifies the figure-eight within Calvo's four possible knot types. Both give $+1$ at every starting vertex, including after reflection, and $-1$ backwards. The replay also independently checks all 35 perturbation polynomials for the centroid fixture.

## How often can isotope labels retain the difference?

Suppose each vertex carries one of $q$ labels and the bonds have no additional decorations. The same cyclic rotation or reversal must transport both the labels and the polygon component. Each nonidentity rotation fixes $q$ words and all five components. Each reversal fixes $q^4$ words and three components. Burnside's lemma therefore gives

$$
N_{\rm straight}(q)=\frac{5(q^7+6q)+21q^4}{14}.
$$

Under ordinary ambient piecewise-linear isotopy, all four knot types are reversible. The count becomes $4(q^7+6q+7q^4)/14$. With two isotope labels the two counts are **74 and 72**, respectively, across 18 inequivalent cyclic patterns up to reversal. Exactly two patterns retain both figure-eight signs. One marks positions 0, 1 and 3, and the other exchanges the two isotope labels. Their consecutive marked-site gaps in the three-site pattern are 1, 2 and 4, so no reflection of the cycle preserves the pattern. The replay enumerates all 128 binary words independently of the counting formula.
