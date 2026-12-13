# What can one view of a ring determine?

[**Tilt the view**](https://www.graviterra.org/stereolib#sl-view) · [Research note (PDF)](view-note.pdf) · [Standalone replay (ZIP)](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/all-views.zip)

Suppose we can identify every atom in a flat image. We also know all bond lengths and the angles between bonds meeting at an atom. Can we tell how far each atom lies in front of or behind the image plane?

[![An ideal chair and boat seen at an angle, with their identical projection between them. The highlighted atoms lie on opposite sides of the plane in the chair and on the same side in the boat.](../../assets/chair-and-boat.svg)](https://www.graviterra.org/stereolib#sl-view)

The drawing in the middle fits both shapes. Four sites lie in one plane. Each of the two coloured sites can independently sit above or below it. Reversing every depth at once leaves two possibilities, a chair and a boat. Their true distances between sites 3 and 6 are about **1.915 and 1.667 bond lengths** respectively. The diagrams number atoms from 1. The [coordinate file](../papers/data/all-views/examples/directions/chair.json) numbers them from 0.

## When does every view work?

Connect each pair of atoms whose distance we know. A bond gives one distance. A bond angle and the lengths of its two arms give another between their tips. For a connected framework of at least five labelled points in generic three-dimensional positions, **every orthographic view determines all depths up to translation and simultaneous reversal if and only if the measurement graph stays connected after deleting any three vertices**.

The word *generic* matters. An ideal chair has extra symmetry and exactly three exceptional viewing axes. We also checked nine isolated rings using printed crystal-derived coordinates as exact inputs. The two sucrose rings and seven rings of β-cyclodextrin each allowed recovery in every direction. These are statements about the specified inputs. They give no tolerance for measurement error.

## What extra information would settle the question?

For a fixed connected placement in three dimensions with nonzero bonds, at most **two distances between weighted centres of atoms** suffice to separate all compatible geometries in every view up to global depth reversal and translation. The weights can depend on the input placement and must work for every view of it. These are exact mathematical measurements.

For the 77-site β-cyclodextrin host, one such distance works only if the two weighted centres coincide on the input. If each distance must be positive on the input, two are necessary and sufficient. On a [seven-site example](../papers/data/all-views/examples/seven.json), one distance identifies the original geometry but two are needed to distinguish every possible pair of answers.

## What if the goal is to read local handedness?

Here the target changes. The observer wants the ordered list of hands at marked sites, using the drawing, the local geometry and extra binary readings. In the synthetic twelve-residue branched glucan there are 60 such sites. A fixed list must work from every direction. A list chosen after seeing the projection can be much shorter.

| Permitted readings | Fixed before the view | Chosen after seeing the view, worst case |
| --- | ---: | ---: |
| Individual hands | 38 | 3 |
| Individual hands or comparisons of two | 20 | 3 |
| Products of any selected signs | 5 | 3 |

These counts use the linkage and geometry assumptions of the note. Products are mathematical observations. Adding a minimum-distance screen changed the fixed individual minimum to 24 and 22 for the two branched conformers. RDKit 2025.09.6 and 2026.09.3 each recovered precisely the predicted one-letter change in all 175 variants across five explicit-hydrogen models.

## What if you can measure only distances between atoms?

[What a distance says about stereochemistry](atom-distances.md) treats ordinary atom pairs. On the 77-atom β-cyclodextrin model, eleven distances chosen in advance determine the relative hands in every view. Fourteen are required for the whole heavy-atom shape up to reflection.

## Inspect the evidence

From the repository root with Python 3.11 or later and assertions enabled, try the three questions below. The commands use the standard library.

```sh
d=docs/papers/data/all-views
python3 -B tools/stereo_all_views.py "$d/examples/directions/chair.json" --axis 1 -2 1
python3 -B tools/view_centroid_distances.py "$d/examples/seven.json" --input-only
python3 -B tools/view_centroid_distances.py "$d/examples/seven.json"
python3 -B tools/glycan_view_panels.py "$d/examples/links/branched-12.json"
```

- [Graph checks](../papers/data/all-views/reports/graphs.json) · [Centroid checks](../papers/data/all-views/reports/centroids.json) · [Molecular checks](../papers/data/all-views/reports/molecules.json) · [Linkage checks](../papers/data/all-views/reports/panels.json)
- Lean checks the [local identity](../../TetraStereo/Combinatorics/ProjectedTurns.lean), [separator argument](../../TetraStereo/Combinatorics/TwoColourSeparation.lean), [conditional connectivity criterion](../../TetraStereo/Combinatorics/ProjectedConnectivity.lean), [ring corollary](../../TetraStereo/Combinatorics/ProjectedRing.lean), [linear measurement criterion](../../TetraStereo/Combinatorics/ProjectedMeasurements.lean) and [two-functionals lemma](../../TetraStereo/Combinatorics/TwoProbes.lean). The six modules contain 53 kernel-only checks. The geometric reduction to the two-distance theorem, sugar counts and numerical examples have separate written arguments and executable checks.
- The [replay package](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/all-views.zip) includes the standalone note and its source, input data with credits, generated coordinates, Python checks and focused Lean logs. See the [build guide](../../BUILDING.md) before any Lean work.

The model does not establish physical stability, experimental resolution or universal IUPAC correctness.
