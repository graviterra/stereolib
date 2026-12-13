# One drawing, 63 ways to assign six double bonds

Take a 72-carbon ring with six double bonds, numbered in a fixed order. The observer knows each carbon’s horizontal and vertical position. Depth is hidden. Under the ideal geometry of this example, **every assignment of five E/Z letters extends to the whole ring**. Yet one of the 64 six-letter patterns fails. If every double bond reads Z, the two ends cannot meet at the same depth.

[Projection study (PDF)](lift-note.pdf) · [Carbon positions](../papers/data/metric-lift/examples/projections/one-hole-18446744073709551614.json) · [Full counts](../papers/data/metric-lift/reports/hex.json) · [Projection study ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/metric-lift.zip)

[When does every viewing direction determine a ring?](all-views.md) The chair and boat example fixes all bond lengths and incident angles and asks how much depth one image can hide.

## Why six matters

A known bond length and its projected length constrain the magnitude of the missing depth step. The possible signs of successive steps are linked by the bond angles. Going once around the ring, the signed steps must sum to zero. This one equation couples choices that look independent in the drawing.

In the signed closure family, two through five sites cannot exclude just one pattern. Six can. The five-site argument reduces the continuous problem to [19 candidate rays](../papers/data/metric-lift/reports/five.json). The six-site example gives 412 sign assignments in 206 depth-reversed pairs across 63 patterns. These are indexed readings. They do not count isolated compounds or equilibrium populations.

**The general result goes further.** Choose a finite list of indexed E/Z patterns and a nonnegative integer for each. An ideal projected ring can realize precisely the prescribed number of depth-reversed pairs for each pattern. Extra double bonds, when needed, are forced to Z. An all-zero request gives inconsistent data. The construction assumes fixed atom registration, ideal bond lengths and angles, planar alkenes and the stated clearance tests. Some distinctions require extremely precise coordinates.

| Number of output sites | Possible sets of patterns with no extra sites | With one extra site forced to Z |
| --- | ---: | ---: |
| 3 | 200 of 256 | 256 of 256 |
| 4 | 53,172 of 65,536 | 65,536 of 65,536 |

The counts include the empty set. [Native enumeration](../papers/data/metric-lift/reports/supports.json) · [Four outputs with a fifth site](../papers/data/metric-lift/reports/four-outputs.json)

## Three notes and four arrangements

Take positions 0, 1 and 4 on a circle of twelve notes. Give each a choice of two positions twelve steps apart on a doubled circle. Each pair either uses the same copy or different copies. Around a triangle the copy changes an even number of times. Reading those changes as E gives **ZZZ, ZEE, EZE and EEZ**.

Two experiments give that simple rule different physical meanings.

- In the [36-carbon projection](../papers/data/metric-lift/examples/compiled/notes-xy.json) the letters describe three actual double bonds. Each pattern has two sign assignments.
- In [four saturated rings](../papers/data/oriented-fiber/chemistry/carriers.sdf), methyl distances encode the same choices. The carriers have no double bonds. Under the note’s support conditions three mean distance counts determine the proportions of all four arrangements. More generally, prescribed mean counts of zero and one can force **every member of a mixture** to satisfy the same system of overlapping constraints.

The [oriented-shape study (PDF)](orient-note.pdf) also asks how large a group of atoms must be measured together. In its symmetric ring family, six atoms suffice to distinguish a template from its mirror whenever orientation-sensitive measurements can distinguish them. Eight suffice to recover one template up to the allowed symmetries. Both bounds are sharp, even given the indexed uppercase assignments. In one pair with 272,160 marked sites the measurements agree through seven atoms. An eight-carbon pattern occurs 137,628 times in one and 137,636 in the other. [Exact witnesses](../papers/data/oriented-fiber/reports/shapes.json) · [Study ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/oriented-fiber.zip)

## Reproduce the results

From the repository root with Python 3.11 or later, run these standard-library checks with assertions enabled.

```sh
d=docs/papers/data/metric-lift
python3 -B tools/polyene_projection.py "$d/examples/compiled/notes-xy.json"
python3 -B tools/polyene_projection.py "$d/examples/projections/one-hole-18446744073709551614.json" | cmp - "$d/reports/hex.json"
python3 -B validation/ring-chronology/check_oriented_shapes.py | cmp - docs/papers/data/oriented-fiber/reports/shapes.json
python3 -B validation/ring-chronology/check_population_panel.py | cmp - docs/papers/data/oriented-fiber/reports/population.json
```

The projection reader yields necessary bounds in general. The paper and separate certificates establish attainment on the examples. Each ZIP includes a replay guide, the complete data and checksums. The projection ZIP includes 1,807 3D records for 457 drawings and 402 higher-precision representative drawings for four outputs. The general proofs are written mathematics with finite checks. They have not been formalized in Lean.

<a id="experimental-extension-to-mixed-descriptors"></a>

## How three carbon positions control a whole ring

[Three methylenes and the stereochemistry of a whole ring (PDF)](mix-note.pdf) · [Standalone study and replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/common-parity.zip)

Choose the distinct sites to read and a finite upper bound on how many times a mirror pair may occur. In the ideal model, the proof constructs one ring for this choice. Varying only the projected positions of three adjacent methylene carbons can then realize every table of mirror pairs up to the bound. A reflection reverses all R/S and M/P letters together while retaining E/Z. A purely E/Z reading contributes two copies per mirror pair. An empty table means the drawing cannot close.

This is an existence theorem for designed constitutions. The 280-carbon example needs differences below 1.53 × 10⁻¹⁶ Å in each projected coordinate. It makes no claim of experimental resolution. The argument is a written proof supported by interval and finite checks.

A [380-carbon input](../papers/data/mixed-projection/switch/carbon-xy.json) records projected coordinates, bonds, scale and error. The [reader](../../tools/mixed_ring_projection.py) returns four candidate strings, each once. They are `RREPEM`, `RSZMEP`, `SRZPEM` and `SSEMEP`. Reflection exchanges R with S and M with P together while retaining E/Z. The first two positions are carbon centres, followed by runs of one, two, three and four double bonds.

With Python and python-flint 0.9.0, reproduce the local interval checks and the finite reader test.

```sh
m=docs/papers/data/mixed-projection
python3 -B tools/mixed_ring_geometry.py "$m/input.json" | cmp - "$m/switch/carbon-xy.json"
python3 -B tools/mixed_ring_projection.py "$m/switch/carbon-xy.json" | cmp - "$m/readback.json"
python3 -B tools/mixed_ring_projection.py "$m/carbon-xy.json" | cmp - "$m/readback.json"
python3 -B validation/ring-chronology/check_mixed_ring_cells.py | cmp - "$m/switch/cells.json"
python3 -B validation/ring-chronology/check_mixed_projection_exchange.py
```

The last test covers all 16 mirror-closed subsets for one centre, one alkene and one two-double-bond run. It also checks a repeated pair and the six-position example, each with shuffled atom and bond indices. The interval replay bounds five derivatives for the three moving carbons. The [Centres 1.0 replay](../papers/data/mixed-projection/switch/centres.txt) checks 16 individual frames in both viewing directions. Neither check establishes a universal chemical naming policy.

### Three projected positions control a four-site test

On a fixed 280-carbon graph, keep 277 projected carbon positions fixed. At the four indexed sites the letters come from R/S, Z/E, M/P and Z/E respectively. Reflection exchanges R/S and M/P simultaneously, giving eight pairs among the 16 possible strings. A set closed under reflection can include or omit each pair independently. That makes 256 sets, including the empty one.

The [finite replay](../../validation/ring-chronology/check_mixed_ring_words.py) generates all 256 sets by changing only projected positions 4, 5 and 6 (zero-based). It reads the drawings back after renumbering atoms and shuffling bonds. The [recorded results](../papers/data/mixed-projection/switch/words.json) include 2,048 candidate sign assignments and a separate 80-table multiplicity check.

[Hide a site and test all 32 choices](https://www.graviterra.org/stereolib#sl-four). Compare the [even drawing](../papers/data/mixed-projection/switch/even-xy.json) with the [odd drawing](../papers/data/mixed-projection/switch/odd-xy.json). Keep any three of the four letters and both allow all eight triples exactly once. Keep all four and their eight-element sets are disjoint. This is an exact-coordinate test in the specified model. The tiny changes in the input are important. These results do not imply that an experimental drawing resolves them.

```sh
m=docs/papers/data/mixed-projection/switch
python3 -B validation/ring-chronology/check_mixed_ring_words.py | cmp - "$m/music/words.json"
python3 -B tools/mixed_ring_projection.py "$m/even-xy.json"
python3 -B tools/mixed_ring_projection.py "$m/odd-xy.json"
```

A [second 380-carbon drawing](../papers/data/mixed-projection/carbon-xy.json) uses a different scale and template. Both drawings return the same four strings and counts.

### Reading the labels from three-dimensional coordinates

The [V3000 replay](../../validation/ring-chronology/check_mixed_ring_chemistry.py) writes and reads 118 structures without supplying stereo labels to the assignment routines. RDKit 2025.09.6 reads tetrahedral centres and isolated double bonds. The replay uses the signed terminal dihedral for longer double-bond runs. The [results](../papers/data/mixed-projection/switch/music/readings.json) cover [four 380-carbon structures](../papers/data/mixed-projection/switch/mixed.sdf.gz), [sixteen 280-carbon structures](../papers/data/mixed-projection/switch/full.sdf.gz), [two 1,215-carbon structures](../papers/data/mixed-projection/switch/series.sdf.gz) and [96 structures encoding musical patterns](music-and-rings.md#choosing-which-measurements-to-make). The exported SDF records include the computed reading for comparison. Their rounded coordinates are for testing 3D readback. Use the integer-grid JSON files for the projection tests.

With NumPy, RDKit and python-flint installed, run from the repository root.

```sh
m=docs/papers/data/mixed-projection/switch
out=$(mktemp -d)
python3 -B validation/ring-chronology/check_mixed_ring_chemistry.py "$out" > "$out/readings.json"
cmp "$out/readings.json" "$m/music/readings.json"
for name in mixed full series; do
  gzip -cd "$m/$name.sdf.gz" | cmp - "$out/$name.sdf"
done
for name in music-0 music-1 music-2 music-3; do
  gzip -cd "$m/music/$name.sdf.gz" | cmp - "$out/$name.sdf"
done
```
