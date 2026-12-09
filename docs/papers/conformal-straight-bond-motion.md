# When does a conformal motion keep molecular bonds disjoint?

A conformal transformation of space can bend a straight bond into a circular arc. If we instead move the atoms and join every bonded pair by a straight segment at every instant, two segments can pass through one another. For a useful family of these motions, **a possible crossing between four initially noncoplanar atoms can be located by solving one quadratic equation**. A second test decides whether the segments actually meet. The same polynomial detects loss of a tetrahedral configuration, including a momentary collapse that leaves the endpoint signs unchanged.

## The four-atom test

Use the standard special conformal transformation, obtained by inversion, translation and a second inversion. A derivation appears in the [University of Bern notes](https://www.physik.unibe.ch/unibe/portal/fak_naturwis/b_paw/a_fphyast/content/e41821/e41822/e140947/e150543/e1052179/files1364414/Ex5_sol_ger.pdf). Fix a direction and scale vector \(d\), let \(a=t d\) for \(0\le t\le1\), and write

\[
 K_a(x)=\frac{x-a\lVert x\rVert^2}{D_a(x)},\qquad
 D_a(x)=1-2a\cdot x+\lVert a\rVert^2\lVert x\rVert^2 .
\]

For \(a\ne0\), \(D_a(x)=\lVert a\rVert^2\lVert x-P\rVert^2\) with pole \(P=a/\lVert a\rVert^2\). Exclude any instant at which an atom reaches the pole. All remaining denominators are positive. At \(t=0\) the map is the identity. Any common translation, proper rotation or positive scale at a given time preserves the crossing and orientation predicates.

**Determinant identity.** For four ordered atoms, form the matrix \(M\) with rows \([x_i^T,1]\). Put \(q_i=\lVert x_i\rVert^2\), and let \(M_j(q)\) be \(M\) with column \(j\) replaced by \(q\). The determinant of the matrix with rows \([K_a(x_i)^T,1]\), multiplied by \(\prod_i D_a(x_i)\), is

\[
 N(t)=\det M
      -t\sum_{j=1}^{3}d_j\det M_j(q)
      -t^2\lVert d\rVert^2\det M_4(q).
\]

To see this, first clear the four row denominators. Add to the final column twice the dot product of \(a\) with the first three columns. The resulting matrix is \(M+q[-a^T,-\lVert a\rVert^2]\). By multilinearity, terms that replace two columns by multiples of \(q\) vanish. This proves the formula even when the initial atoms are coplanar.

If \(\det M\ne0\), the atoms have a unique circumsphere with center \(c\) and radius \(R\). Since \(q_i=2c\cdot x_i+R^2-\lVert c\rVert^2\), the formula becomes

\[
 N(t)=\det M\,[1-2a\cdot c+\lVert a\rVert^2(\lVert c\rVert^2-R^2)].
\]

For \(t>0\) and \(d\ne0\) the bracket is \(\lVert a\rVert^2(\lVert P-c\rVert^2-R^2)\). Thus the four transformed atoms become coplanar exactly when the moving pole reaches their original circumsphere. Tangency gives a double root. For a required nondegenerate tetrahedron even that single instant invalidates the path.

## From a coplanarity event to a graph test

For nonincident bonds AB and CD, a contact requires coplanarity of their four endpoints. If \(N\) is nonzero, evaluate the transformed closed segments at every real root in the time interval. A root can represent a crossing, an endpoint contact, an overlap or a near miss where the supporting lines meet outside the bonds. All are distinguished by ordinary exact segment tests. For example, the [replay](../../validation/ring-chronology/check_conformal_bond_motion.py) constructs one crossing and one near miss at the same time \(t=1/2\).

If \(N\) vanishes identically, the four vertices remain coplanar. Partition time at the isolated collinearities of any three vertices. They can be found by clearing denominators in a vector cross product and taking the common roots of its three coordinates. On an open interval between these events the planar order cannot change. A triple that is permanently collinear cannot exchange order without two vertices coinciding, which the conformal map excludes. An exact segment test at every event and one point in each interval therefore suffices. The replay includes a four-atom example that stays coplanar throughout and first touches halfway along the path.

Incident bonds can overlap only when their two rays become collinear and point in the same direction. The same triple test catches this, as well as an isolated atom on a nonincident bond. Distinct finite input vertices remain distinct away from poles. These cases exhaust failure of a straight-segment embedding of a finite simple graph. Preserving local configurations adds the corresponding ordered tetrahedra to the checks. To keep a center strictly inside its ligand tetrahedron, start from an interior point and test both the ligand determinant and the four determinants that replace a ligand by the center.

For any list of initially nondegenerate tetrahedra this gives a particularly simple criterion. Every protected sign survives the full motion if and only if the pole ray avoids all their closed circumspheres and the balls they enclose. The pole starts outside every ball at infinity. Touching a sphere is enough to invalidate strict nondegeneracy. This criterion concerns tetrahedra; disjoint bonds require the separate intersection tests above.

The [reference implementation](../../tools/conformal_bond_motion.py) takes rational coordinates and returns an obstruction with its exact time, or confirms the entire specified motion. If SymPy cannot decide an algebraic sign, the implementation raises an error and gives no safety certificate. The replay checks repeated roots, an atom reaching the pole and persistent coplanarity. Run `python3 validation/ring-chronology/check_conformal_bond_motion.py` with SymPy installed.

## Chemical scope

This test can screen candidate motions for any straight-bond graph using the stated conformal path. It imposes neither fixed bond lengths nor energetic limits. There is no guarantee that a conformal path exists between two structures in the same topological class. Calvo showed that fixing the number of straight polygon edges can already divide a single topological knot type into different geometric classes. [*Geometric Knot Spaces and Polygonal Isotopy*](https://arxiv.org/abs/math/9904037).

The [archived saturated diether models](data/diether-hydrogenation/README.md) give a molecular example of an unavoidable local failure. Use their coordinate origin as the intended terminal inversion pole. For each indicated carbon, the replay obtains its three heavy neighbours from the full bond table. It computes the signed power of the origin, \(\lVert c\rVert^2-R^2\), for the sphere through these four atoms from the exact deposited decimal coordinates.

| Negative ring state, ordered local assignments | Center | Power of the origin (Å²) |
|---|---:|---:|
| RRRS | C43 | −10.9554 |
| RSRS | C43 | −10.6795 |
| SRSS | C19 | −8.8707 |

The origin is inside all three respective spheres. Whatever direction is used to bring the pole from infinity, any continuous proper conformal motion ending with this pole reverses the indicated four-point determinant, provided the atom positions stay finite. The carbon must become coplanar with its three heavy neighbours at some instant. This violates the study’s requirement that it stay strictly inside its four-ligand tetrahedron. It does not by itself establish inversion of the ordinary R/S assignment or a chemical reaction. It explains why changing the axis of an otherwise unmodified inversion cannot solve these three cases. A different terminal pole or a nonconformal adjustment remains possible.

The [saturated diether end-exchange study](saturated-diether-end-exchange.md) motivated the test. Its molecular certificates use piecewise-linear interpolation between waypoint geometries, including local changes around the stereocenters. Passing those certificates does not establish that the corresponding continuous conformal orbit of the unadjusted atoms would have passed this test.
