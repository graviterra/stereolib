# Which isotope patterns protect the handedness of interlocked carbon rings?

[Download the coordinate files and replays](data/alkene-link-types/reproduction.zip). Run the molecular checks from the extracted directory.

For the [four computed alkene-linked hydrocarbon structures](alkene-oriented-ring-linking.md), an explicit continuous motion takes each unlabelled heavy-atom graph to its mirror without any bonds crossing. Each motion keeps the bond joining the rings in place as a graph edge. It necessarily passes through a geometry where the two same-side alkene arm pairs cease to be defined. These coordinates answer a topological question. They impose no bond-length, angle, or electronic-energy constraint.

The answer changes upon isotope labelling. On the four linked backbones, and on the two separately optimized interlocked ketone products, the isotope-coloured heavy-atom graph is **topologically chiral exactly when the rooted isotope sequence on each ring differs from its reverse**. The four separated-ring controls can be moved into a plane while preserving every vertex identity. Their bare heavy-atom embeddings therefore admit a mirror motion for every carbon isotope pattern.

## Why both rings matter

Start at the alkene carbon in each ring, or at the carbonyl carbon after cleavage. Read the carbon isotope labels around the ring in each direction. Reversal fixes the starting carbon.

* If the words differ, their lexicographic order gives a direction that every isotope-preserving graph isomorphism must respect. If this holds on both rings, their oriented linking number is nonzero and changes sign under reflection. The conclusion also holds when the rings can exchange, because exchanging components preserves the oriented linking number.
* If either word is reversible, use the certified motion that reverses that ring alone. It keeps the identity of every vertex of the other ring at its mirrored endpoint. At the symmetric midpoint the reversed ring's vertices reflect to their equal-isotope partners. The certificate is a sufficient construction for **every** such colouring on that coordinate fixture.

In a 24-carbon ring the root and antipodal carbon are the two sites where placing one ¹³C leaves the sequence reversible. With one ¹³C on each ring of the C₄₈ backbone, 22 × 22 = **484 of the 576 indexed placements** make the bare linked embedding topologically chiral. A total of 92 placements admit a mirror path. If both labels are placed on one ring, the other ring can still reverse and no topological mirror obstruction remains on these fixtures. A reversible isotope word does not imply that the molecular alkene with its local geometry retained is achiral.

## The paths and their verification

Let *Xᵢ* be the deposited coordinates. Let π reverse one chosen ring about its root and fix every other vertex. For an unlinked control use the identity permutation. Let *R* be reflection in the plane through the origin with the normal specified below. The entire motion is

`Xᵢ(t) = (1 − t) Xᵢ + t R Xπ(i),  0 ≤ t ≤ 1.`

At halfway, applying *R* to vertex *i* gives vertex π(*i*). Since π is an involution and a graph automorphism, the second half of the path is the reflection of the first half with vertices permuted. Every midpoint bond is present. In the ketones this includes the carbonyls. For the free controls *R* fixes every midpoint vertex pointwise.

| Structure | Normal for reversing the first ring | Normal for reversing the second ring | Distinct heavy-bond pairs per path |
|---|---|---|---:|
| Linked 12 + 12 alkene | (0, 1, 0) | (0, 0, −1) | 300 |
| Linked 16 + 16 alkene | (0, 1, 0) | (1, 0, −3) | 528 |
| Linked 20 + 20 alkene | (−1, 3, 0) | (−1, 0, −3) | 820 |
| Linked 24 + 24 alkene | (−1, 3, 1) | (1, −1, −5) | 1,176 |
| Interlocked 12 + 12 ketones | (1, −3, 0) | (0, 0, −1) | 325 |
| Interlocked 16 + 16 ketones | (1, 11, 0) | (1, 0, −5) | 561 |

The coordinates in the SDF have four decimal places. The verifier reads their integers exactly and uses a common denominator for the symmetry midpoint. For each pair of nonincident bonds it finds a fixed normal along which both endpoints of one bond project strictly beyond both endpoints of the other, at both ends of the half-interval. All four pairwise differences are affine in time, so separation holds for the **entire interval**. The offset of the separating plane may change with time. For incident bonds the verifier puts their two outgoing directions strictly on opposite sides of a plane through the shared endpoint. This also prevents zero bond length. These checks give an isotopy of the embedded polygonal graph, with no bond crossing and no singular vertices. The numerical fit of a reflection plane alone would not establish this.

This motion of the graph extends to an ambient isotopy. To see this directly, assign each vertex its path velocity and interpolate along the edges. On the compact time interval the verified strict separations give a positive minimum separation for nonincident edges, positive minimum lengths, and a positive lower bound on the angle between incident outgoing rays. Consequently this continuous velocity is uniformly Lipschitz on the moving graph. For each component of the velocity, extend its values to all of space by taking the minimum over graph points *y* of the value at *y* plus *K* times the distance to *y*, with *K* a common Lipschitz bound. The extension agrees on the graph and is Lipschitz in space and continuous in time. A spatial cutoff equal to one around the swept graph gives a global flow carrying precisely the prescribed graph motion.

The test covers **16 complete mirror motions with 10,244 exact bond-pair certificates** and verifies that all eight linked alkene midpoints have undefined carrier matching. For the deposited 3D embeddings this rules out intrinsic handedness of the unlabelled bare graph as the cause of the earlier ±1 distinction. It says nothing about the energy or lifetime of a physical enantiomer. [Standalone verifier, including all plane normals](../../validation/ring-chronology/alkene_link_mirror_path.py)

```sh
python3 validation/ring-chronology/alkene_link_mirror_path.py
```
