# Straight-bond motions for both linked diethers

The sixteen files contain paths between the deposited [MMFF94 structures](../diether-hydrogenation/mmff-stereo-orbits.sdf.gz). They exchange the two constitutional ends of the negative ring state and match each positive state to the mirror of its end-exchanged partner. Throughout each path the 74 heavy-atom bonds and the four stereochemically decisive C–H bonds are straight. None intersects another except at a shared atom. All four local configurations remain fixed, with each central carbon strictly inside the tetrahedron of its four ligands.

## What the files contain

Each NumPy archive has one field, `path`, with shape (number of frames, 76, 3) and signed 64-bit integer coordinates in millionths of an ångström. Motion between successive frames is linear in each coordinate. Rows 0–71 are the heavy atoms in the deposited source order. Rows 72–75 are the single hydrogens attached to carbons 19, 33, 43 and 57 in the one-based molecular numbering.

The filename gives the source R/S string in that order. For `negative` the destination is the packet record with the reversed R/S string. There are six files because four strings are palindromes and the twelve others form six unordered pairs. For `positive` the destination is the end-exchanged record with the complemented reversed string, reflected in the plane x = 0. There are four strings fixed by this operation and six unordered pairs, giving ten paths. The permutation of the destination atoms is inferred from the constitution. It maps the four centres in reverse order, and each explicit hydrogen travels with its centre.

## How the paths were found

The [orthogonal diamond representatives](../../../../validation/ring-chronology/check_diether_diamond_symmetries.py) suggested a way to bring a terminal loop through the outside of the diagram without passing through another bond. Start with the heavy atoms near the three diamonds. Stereographically lift their positions to the unit three-sphere, with scale √21. Rotate by π in the two-dimensional plane containing the fourth coordinate axis and the direction (1, 2, 2)/3 in ordinary space. The pole approaches through an open octant away from the three diamond planes. After projecting back and applying a proper rotation the terminal loops have exchanged. Intermediate conformal maps curve straight segments, so this observation alone supplies no straight-bond path. The waypoints use the images of atom positions and explicitly join successive atoms by straight bonds.

At each intermediate stereocentre the position of one ring neighbour was adjusted along the normal to the plane of the other two heavy neighbours and the centre. This maintained a chosen sign and a nonzero height. Its hydrogen was placed in the opposite direction to the sum of the three outward unit bond vectors. The source and destination hydrogens retain the coordinates of the deposited models. Linear interpolation in several stages connects the distorted diamonds to those endpoints. Some coarse interpolations produced a degenerate centre. Using the other ring neighbour for that correction or increasing the number of frames yielded the paths deposited here. These motions were constructed for topology and stereochemistry. They are not force-field pathways and impose no realistic bond-length or energy bounds.

## Replay

Run the following in the repository's RDKit and NumPy environment.

```sh
python3 validation/ring-chronology/check_diether_straight_paths.py
```

The [verifier](../../../../validation/ring-chronology/check_diether_straight_paths.py) first checks both endpoints against the coordinate packet and the molecular graph. It promotes all waypoint coordinates to unbounded integers. On every time interval it certifies all 3,003 bond pairs and all four centres. The centre checks bound the five signed tetrahedral determinants, including each substitution of the central atom for a ligand. These are closed-interval tests with exact integer arithmetic. Finite sampling or comparison of stereo labels at the endpoints would be insufficient. The other 132 CH₂ hydrogens have no coordinates in these sixteen files.

The [classification report](../../saturated-diether-end-exchange.md) gives the separate obstructions to forbidden exchanges and the unlinked controls.

The [all-atom replay](../../../../validation/ring-chronology/check_diether_all_atom_paths.py) reconstructs and verifies all 132 remaining hydrogen trajectories from the original endpoints and the 76 supplied rows. [Counts and leaf-removal theorem](../../straight-bond-ring-configurations.md)
