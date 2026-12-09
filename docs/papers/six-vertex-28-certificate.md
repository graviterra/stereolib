# Why one six-vertex graph has exactly 28 labelled straight-bond configurations

Take the complete graph on vertices 1 through 5. Add vertex 0 and the two edges 4–0 and 0–5, leaving the original 4–5 edge in place. With these labels fixed, **exactly 28 path components** occur among its embeddings by nonzero straight edges in three dimensions. Lengths and angles may vary. This graph has graph6 code `EJ~w`. The [historical comparison](six-vertex-motion-census.md) treats its catalogue identification separately.

## A direct lower bound with three drawings

The [invariant replay](../../validation/ring-chronology/check_six_vertex_28_invariants.py) starts from three explicit six-vertex drawings with coordinates from −2 through 2. It applies the graph's 12 automorphisms and reflection, then measures three quantities.

1. **Five-vertex sign.** On vertices 1 through 5 take the majority sign of the alternating signed volumes obtained by omitting each of the five vertices in turn. These numbers form the affine dependence of the five points, up to a positive factor under a proper affine map. They cannot all vanish in an embedded K₅. Three collinear vertices are impossible because the complete graph has the edge joining the two outer vertices. Consequently at most one coefficient can vanish. If one vanishes, the four coplanar points must consist of one vertex inside the triangle formed by the others. A convex quadrilateral would have two intersecting edges along its diagonals. The four nonzero coefficients therefore split 1 to 3 in sign, so the majority survives either choice of sign at the zero.
2. **Triangle linking.** The cycles (0,4,5) and (1,2,3) have a signed linking number. The replay computes it by intersecting one triangle with the oriented boundary of the other and checks it against an independent crossing-diagram sum.
3. **The six Hamiltonian cycles.** Read each in the order (0,5,i,j,k,4) for one permutation of (1,2,3). [Calvo's six-stick invariant](https://arxiv.org/pdf/math/9904037#page=11) distinguishes the unknot and both curls of each handed trefoil. The labelled first vertex and direction are held fixed. Exact Jones polynomials independently check the ambient knot type.

Four readings have no knotted Hamiltonian cycle. Their (five-vertex sign, linking number) pairs are (−1,−1), (−1,0), (+1,0) and (+1,+1). The other 24 each have exactly one trefoil cycle. Each of the six choices of cycle occurs with both trefoil hands and both curls. Dropping curl leaves only 16 distinct readings. The three drawings therefore establish the lower bound without any six-point census.

## A direct census of six-point positions

Here is a separate way to cover the coordinate space for the upper bound. Call six points *uniform* if none of their fifteen four-point volumes vanishes. The first four then form a tetrahedron. Hold its orientation fixed and put it in standard position by a proper affine transformation. Write the barycentric coordinates of the remaining two vertices as xᵢ and yᵢ, and set rᵢ=yᵢ/xᵢ. Uniformity means that all xᵢ and yᵢ are nonzero and the four ratios are distinct. Indeed the remaining four-point volumes, up to an orientation convention, are single entries xᵢ or yᵢ and two-by-two minors xᵢyⱼ−xⱼyᵢ.

Record the tetrahedron orientation, the signs αᵢ of xᵢ, the increasing order of the ratios and the number k of negative ratios. To see which records occur, seek positive weights aᵢ such that both sums S=Σαᵢaᵢ and T=Σαᵢaᵢrᵢ are positive. Then xᵢ=αᵢaᵢ/S and yᵢ=αᵢaᵢrᵢ/T are legitimate barycentric coordinates. Their actual ratios differ from the input rᵢ only by the common positive factor S/T. Every uniform realization arises this way.

There are precisely two ways to make both sums positive.

* A positive rᵢ has αᵢ=+1. A sufficiently large weight for that index suffices.
* Or two negative ratios satisfy rᵢ>rⱼ, with αᵢ=+1 and αⱼ=−1. Choose 1<aᵢ/aⱼ<|rⱼ|/|rᵢ| and take the other weights sufficiently small.

For necessity, assume there is a positive α but neither alternative holds. Let c be the greatest r at an index with positive α. Then c<0. Each negative-α index has r≥c and every positive-α index has r≤c, so T≤cS. This contradicts S,T>0. If every α is negative, S is already negative.

Each feasible record defines a connected realization space. The ordered ratios with fixed signs form a convex open region. Above any one ratio vector, the allowed weights also form a nonempty open convex set. Along a segment of ratios a valid choice of weights stays valid on a neighbourhood. Cover the segment by finitely many such neighbourhoods and interpolate between successive choices within the convex overlap fibre, pausing the ratios during each change. Interpolation within the endpoint fibres recovers prescribed weights at both ends. The normalization formulas continuously map these paths back to point positions with all oriented volumes retaining their signs. Proper affine changes before or after the path are available because the orientation-preserving affine group is connected.

For either orientation, testing the 16 possible α patterns and the 24 orders gives **360, 336, 312, 288 and 264** feasible records for k=0,1,2,3,4 respectively. Their sum is 1,560 per orientation, hence 3,120 in total. An embedded nonuniform input can move an arbitrarily small distance to a uniform one inside the open space of valid graph embeddings. This derivation requires no Gale diagram or transition rule between coordinate regions.

## Connecting every case by verified paths

The [upper-bound replay](../../validation/ring-chronology/check_six_vertex_28_forest.py) remeasures the barycentric records of [3,120 archived integer point configurations](data/six-vertex-motion/ej28-realizations.tsv.gz). Exactly one of each feasible record occurs. It then reads [3,092 connections](data/six-vertex-motion/ej28-forest.tsv.gz). Each selects four labelled vertices forming tetrahedra of the same orientation at the two endpoints. Apply proper affine changes to bring the chosen tetrahedra into coincidence. Keep those four vertices fixed and linearly interpolate the remaining two.

Across those motions the replay checks all **204,072 bond-pair intervals**. Integer separating-plane certificates, with subdivisions where required, produce 326,853 terminal checks. Incident bonds meet only at their common vertex and the disjoint bonds never intersect. The connections form 28 trees and their roots have the 28 distinct geometric readings above. Thus the upper and lower bounds agree.

The integer point configurations were generated using the project's Gale construction. The upper-bound verifier receives only coordinates and lists of vertex indices. It does not import a Gale catalogue, adjacency predicate or component solver. Its exhaustive coverage follows instead from the independent barycentric parametrization above. The conclusion concerns labelled straight-edge embeddings. It makes no claim about chemical energetics or allowable variations under fixed bond lengths.
