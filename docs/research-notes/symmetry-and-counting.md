# How many sites must we compare together?

[Research notes](README.md) · [Sign correlations (PDF)](intrinsic-signs-note.pdf) · [Branched ligands (PDF)](intrinsic-forks-note.pdf)

Imagine a ring with no marked starting point. Two drawings can number the atoms differently. Matching each site separately can hide an inconsistency because **one atom correspondence must work for the whole drawing**.

Give each local order a sign, +1 or −1. Pick some sites, multiply their signs, then average over the permitted atom correspondences, transporting the local orders along with the atoms. If two averages differ, the records cannot represent the same configuration under those correspondences. The *order* of this test is the number of sites multiplied together. Computing the average can require the whole record.

## A mirror that needs seven sites

For a single binary configuration with the specified cyclic shifts and reversal action, **seven sites suffice to distinguish a configuration from its mirror whenever the two are inequivalent**. A 720-site example needs all seven. In zero-based indexing the positions 0, 1, 2, 4, 6, 15 and 22 give a signed average of 2/45, with opposite sign on reflection.

| Comparison | First distinguishing order in the example | Evidence |
| --- | ---: | --- |
| A 720-site ring and its mirror | 7 | [Ring record](../papers/data/intrinsic-signs/chemistry/ring-720/record.smi) |
| Two ring records with four readings per repeating cell | 8 | [Two polyenes](../papers/data/intrinsic-signs/chemistry/eight/) · [Exact calculation](../papers/data/intrinsic-signs/reports/eight.json) |
| A branched substituent with 2,047 configured sites and its mirror | 11 | [Cyclohexane example](../papers/data/intrinsic-signs/chemistry/fork-10/) · [Bromine control](../papers/data/intrinsic-signs/chemistry/fork-10-br/) |

The branched example admits exchanges inside the substituent. Its symmetry is different from the ring action, so the seven-site bound does not apply. The [branched-ligand proof](intrinsic-forks-note.pdf) identifies the extremal pair using the Thue–Morse sequence. These are comparisons of assigned local orders. They do not certify stable three-dimensional structures.

The [sign-correlation note](intrinsic-signs-note.pdf) gives the reconstruction argument. [OddCorrelation.lean](../../TetraStereo/Combinatorics/OddCorrelation.lean) checks a conditional algebraic step. The [population study](ring-populations.md) asks a different question, counting independent draws from a distribution instead of sites within one record.

## When a stereochemical comparison counts solutions

An **exact cover** picks rows of a list so every item appears exactly once. For example, in [this five-row problem](../papers/data/moving-sites/examples/yes.json), choosing {1, 5, 6} and {2, 3, 4} covers 1 through 6 exactly once. Choosing {1, 2, 5} and {2, 3, 4} would repeat 2 and miss 6. The constructions below translate this counting question into several kinds of stereochemical record.

| Construction | What is counted |
| --- | --- |
| [Twin branches (PDF)](twin-branches-note.pdf) | At a specified order, the probability difference between two populations, with a known scale factor, recovers the cover count. [Examples](../papers/data/twin-branches/examples/) |
| [Finite atom actions (PDF)](finite-actions-note.pdf) | In a 600-carbon example only 1,050 of more than 138 quintillion graph maps match any occupied record across two populations. [Coordinate records](../papers/data/finite-actions/chemistry/ports/) |
| [Marked carbon rings (PDF)](ternary-rings-note.pdf) | Two problems use identical molecular files. Changing which frame reversals are permitted moves the first distinction from 12 draws to 16. [Problem files](../papers/data/ternary-rings/examples/) |
| [Carbon skeletons (PDF)](composite-rings-note.pdf) | The allowed exchanges realize any binary linear space of sign changes on fixed output sites. At the constructed threshold, the squared mirror distance yields the cover count. [Carbon examples](../papers/data/composite-rings/chemistry/carbon/) |
| [Moving sites (PDF)](moving-sites-note.pdf) | Every measured site can move. At the critical order, each solution corresponds to one rotation class of nonzero products. [Records](../papers/data/moving-sites/chemistry/moving_cover/) |
| [Linked chairs (PDF)](diamond-note.pdf) | Each solution has exactly one extension to the auxiliary signs and indexed chair placements after fixing a reference. Different chair records share variables and have separate coordinates. [Geometry and logic](../papers/data/diamond-transport/chemistry/logic/) |

The [101-rung example](../papers/data/moving-sites/examples/ladder101.json) has **927,372,692,193,078,999,176** indexed covers. The [direct certificate](../papers/data/moving-sites/examples/ladder101-proof.json), [fixed-carbon construction](../papers/data/composite-rings/reports/carbon-ladder101.json), [moving-site construction](../papers/data/moving-sites/reports/moving_cover-2025.json) and [linked chairs](../papers/data/diamond-transport/reports/logic.json) give the same count. This counts solutions to the input problem. It makes no prediction about the number of compounds that could be isolated.

## Replay

The first commands use the Python standard library. Run from the repository root with assertions enabled.

```sh
d=docs/papers/data
v=validation/ring-chronology
e="$d/moving-sites/examples"
python3 tools/exact_cover.py "$e/ladder101.json" --verify "$e/ladder101-proof.json"
python3 tools/odd_correlations.py --seven
python3 tools/cell_correlations.py --eight
python3 tools/fork_correlations.py --parity-height 10
```

For the molecular replays use Python 3.12, RDKit 2025.09.6, NumPy and igraph 0.11.9. Some examples are large. Run the checks individually.

```sh
python3 "$v/check_frame_orbit.py" "$d/intrinsic-signs/chemistry"
python3 "$v/check_cell_correlations.py" "$d/intrinsic-signs"
python3 "$v/check_fork_correlations.py" "$d/intrinsic-signs"
python3 "$v/check_twin_branch_sdf.py" --read-dir "$d/twin-branches/chemistry"
python3 "$v/check_stereo_port_law.py" --read-dir "$d/finite-actions/chemistry/ports"
python3 "$v/check_carbon_cover.py" "$d/composite-rings"
python3 "$v/check_moving_cover.py" "$e" --ladder
```

The ten large SDF files in the [marked-ring data](../papers/data/ternary-rings/chemistry/) use gzip compression. To check them without modifying the deposited files, unpack them into a fresh directory. This requires about 80 MB of working space.

```sh
t="$d/ternary-rings"
out=$(mktemp -d)
for file in "$t"/chemistry/*.sdf.gz "$t"/chemistry/*/*.sdf.gz
do
  relative=${file#"$t/chemistry/"}
  mkdir -p "$out/$(dirname "$relative")"
  gzip -dc "$file" > "$out/${relative%.gz}"
done
python3 "$v/check_ternary_sdf.py" "$t/examples" "$out"
```
