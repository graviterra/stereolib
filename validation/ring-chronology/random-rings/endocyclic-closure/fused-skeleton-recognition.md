# Recovering historical vacancy sites from fused carbon skeletons

The CIP 1966 reader can take a fully written carbinol, identify the indenylide, fluorenylide or phenalenylide component from its bonds, and compare its ligands. A caller supplies the atom index of the stereocenter and coordinates. The reader selects the applicable ring systems from three source-backed skeletons. For a constitutionally distinct fused ion, the chemical choice of ring systems remains open. [Public entry points](../../../../TetraStereo/Engine/PublicAPI.lean) · [Cahn, Ingold and Prelog (1966), pp. 393–394](https://doi.org/10.1002/anie.196603851)

| Monoanion | Matching constraint from the historical convention | Eligible vacancy sites | Duplicate at an eligible carbon |
|---|---|---|---:|
| Indenylide | Preserve the outer six-membered ring | Positions 1 and 3 | 3 |
| Fluorenylide | Preserve both outer six-membered rings | Bridge carbon, position 9 | 0 |
| Phenalenylide | Permit every feasible single vacancy | Six peripheral carbons and the central carbon | 36/7 |

At other sites the carbon duplicate has atomic number 6. The engine calculates the eligible sites by matching the remaining atoms under the specified constraints. It tests the written charges, valences and double bonds separately. The historical position of the vacancy can differ from the position of the formal charge in the input drawing. [Matching implementation](../../../../TetraStereo/Engine/RingMancudePositions.lean) · [Why maximizing saturated hexagons loses a phenalenylide site](retained-ring-systems.md)

## When a reference assignment transfers to another numbering

For an isomorphic target, the set of eligible atoms transfers unambiguously exactly when every bond-preserving permutation of the reference atoms maps that set onto itself. Lean proves this criterion for arbitrary graphs and arbitrary sets of marked vertices. It also proves that the executable search enumerates precisely the permutations preserving the entire adjacency matrix, and that injective renumbering preserves and reflects each alignment. Thus missing bonds carry as much information as present ones. [Kernel-checked theorems](../../FusedSkeletonRecognition.lean)

The implementation checks every alignment and requires identical vacancy sets. The reference skeletons have two, two and six automorphisms respectively. The replay verifies that all of them preserve their prescribed sites. It also tests 35 sparse renumberings with reversed atom lists and edge directions. One negative control fuses a second benzene onto the six-membered side of indene. It has the same ring sizes, atom count and degree sequence as fluorene. Its connectivity fails the fluorene test. [Executable controls](../../FusedMonoanionReplay.lean)

## Three tetrahedral comparisons

The indenylide drawing compares attachments at positions 1 and 2. The fluorenylide drawing compares its bridge carbon with a cyclopentadienide attachment. In the new phenalenylide drawing each ring attaches through a peripheral carbon. One attachment can carry the vacancy and the other cannot. The two real carbon neighbors tie in sphere II, and the second arm wins because its duplicate is 6 against 36/7. On the specified wedges all three comparisons give R and all three reflections give S. These are constructed carbinols. The literature supplies the conventions for the individual ions. [Molecular replay and coordinates](../../FusedMonoanionReplay.lean)

The replay runs 11 paired indenylide drawings, 22 fluorenylide drawings paired cyclically with the five cyclopentadienide forms, and 20 paired phenalenylide drawings. Each calculation repeats with reversed bond records and directions. Those 106 molecular inputs exercise the recognition, comparison and coordinate-based descriptor entry points. [Earlier indenylide controls](fused-vacancy-weights.md) · [Earlier fluorenylide controls](retained-ring-systems.md)
