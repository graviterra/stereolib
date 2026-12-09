# Orientation-sensitive names for a marked single ring

The two 40-carbon SDFs use identical polygon coordinates on the ten-row arc presentation of [8₁₇ in the Knot Atlas](https://katlas.org/wiki/8_17). Each horizontal segment passes underneath any vertical segment it crosses. The ramp on each vertical segment lifts it in z. Marks at 0, 1 and 3 in one direction are read in reverse in the second file, with no change to connectivity. The arbitrary drawing units and implicit hydrogens provide a schematic topological example. The [C₂₁₂ calculation](../knotted-carbocycle/README.md) is a separate force-field model.

The common Standard InChIKey is `AKOZSKYOLYZEAW-NLQHJZJRSA-N`. Both rooted molecular incidence codes agree. The names found by the coordinate reader are `8_17/atlas` and `8_17/reverse`. These strings denote opposite orientations of the Knot Atlas planar diagram read in Regina’s PD convention. They are research identifiers. The decorated graph and the orientation entry together constitute the name.

Tested with RDKit 2025.09.6, NumPy, Regina 7.4.1 and pynauty 2.8.8.1. From the repository root, with those packages available, run:

```sh
python tools/single_ring_name.py docs/papers/data/single-ring-names/forward-817.sdf
python validation/ring-chronology/check_single_ring_name.py
python validation/ring-chronology/check_knot_meridian_colourings.py
```

The full unicyclic name contains the canonical adjacency structure and may be long. The Python and compiled dependencies have finite resource limits. The default knot search refuses unresolved comparisons instead of treating exhausted searches as inequality. Do not use the unlimited option for ordinary screening.

[Classification and proof](../../registration-and-ring-names.md) · [Lean registration theorem](../../../../validation/ring-chronology/RingStateRegistration.lean)
