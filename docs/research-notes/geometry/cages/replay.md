# Replay guide · When every small set of ring orientations fits

[Geometry studies](../) · [Download the ZIP](../../packages/cage-proofs.zip) · [Study](README.md) · Run commands from the extracted ZIP.

[Research note](cages-note.pdf) · [Interactive proof](turns.html) · [Eight carbon frameworks](cages.sdf)

## Results

Take a strip with L ≥ 5 rail steps, unit carbon bonds and ideal tetrahedral angles. Require every distinct nonbonded carbon pair, including pairs two bonds apart, to have distance at least r in bond lengths. The recorded data are L − 1 indexed orientation signs along one rail.

| Inclusive minimum r | What can be inferred from the signs |
| --- | --- |
| 0 ≤ r ≤ 1 | No fixed number of signs per test suffices across all lengths. |
| 1 < r ≤ √(8/3) | Exactly eight words occur at each length. The interior signs alternate and either end is free. Pair tests suffice. |
| r > √(8/3) | No placement exists. The two outer atoms of every rung are already √(8/3) apart. |

For a strict minimum, equality at either threshold moves to the next row. Every word that can clear one bond length strictly has some realization attaining the largest possible minimum distance. This is an existence statement. It gives no continuous path from one realization to another.

A 21-carbon strip has seven two-bond rungs. The five internal signs −+++−, ordered by previous rail atom, next rail atom and rung centre, force X1 and X5 to coincide. Freeing any one sign restores an embedding. Open `turns.html` locally to see all 32 subsets. The app enumerates the seven turns including the two end choices. Of 128 candidates, 88 are embedded.

For any k the note constructs a single impossible assignment whose every restriction to at most k entries extends on the same graph. Thus even joining all exact k-site projections of the recorded hands loses information. The proof allows free torsions in three dimensions. A positive, size-dependent error bound also follows by tracking a rotating frame. This is a geometric example of the [classical decomposability question](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf). It leaves room for exact local algorithms that pass extra state.

The constructive result uses the graph of all six-cycles joined by shared paths of at least two bonds. One connected component containing at least two cycles must cover all carbon sites. It need not cover every bond. Exact propagation gives a finite test under the carbon model and a polynomial test under the separate saturated model. Real conformations can fall outside both. The experiments do not establish a universal IUPAC result, historical priority, energy minima or synthetic feasibility.

## Reproduce

Use Python 3.11 or newer with assertions enabled. The three replays use the standard library. Run from the extracted package root.

```sh
sha256sum --quiet -c SHA256SUMS
mkdir -p tmp/replay
python3 -B validation/ring-chronology/check_hexagon_cages.py --examples tmp/replay/examples > tmp/replay/cages.json
python3 -B validation/ring-chronology/check_hexagon_turns.py > tmp/replay/turns.json
cmp reports/cages.json tmp/replay/cages.json
cmp reports/turns.json tmp/replay/turns.json
python3 -B tools/hexagon_cages.py --bare examples/five-hands.json
python3 -B tools/hexagon_cages.py examples/bridged18.json
```

The 3D solver independently checks the release counts by rational propagation and segment tests. It tests 96 relabellings of eight graphs and closes ordinary and reversed strips of six through eight rungs. The long-strip script works in integer coordinates in the plane with a discrete height. It checks the duplicated rail vertices, changed hand sets, all local distances through 12 rungs, the hypotheses for the longer-range bound and one complete distance matrix. Lean checks the general strip obstruction and moving-frame bound. These runs are finite controls.

## Model choices

* Input is a JSON object with a positive integer `n`, undirected `edges` as index pairs and optional `hands` as pairs of atom index and sign (+1 or −1). Use consecutive indices starting at zero. No duplicate edges, loops or isolated vertices. A hand is the determinant sign for the first three carbon neighbours sorted by index. At A in the strip the order is previous, X, next, so negate the turn signs printed in the note. No CIP ordering is inferred.
* `--bare` tests an embedded carbon skeleton with unit bonds and tetrahedral angles and no contact floors. It enumerates the undecided ring choices, returns the total number of labelled placements modulo proper rigid motions and gives one representative when successful. Exponential runtime is possible.
* The default saturates unused tetrahedral directions with H. The lengths are 154 and 109 pm. It requires squared distances in pm² strictly above 23716 for nonbonded CC, 30361 for nonparent CH and 33856 for different-parent HH. These cutoffs were chosen for the theorem. They are not physical standards. The stronger completion bounds in the note are separate analytic tests, checked in the contact table.
* `outside` marks a graph without a qualifying cover. An elementary contradiction can be detected before the cover search. Coordinates are rational strings in units of 1/√3 pm. Atom order for H follows the emitted list with the parent recorded first. In the SDF, each entry is a rounded ideal carbon placement in ångströms with implicit H. If the default rejected it, the SDF uses a carbon-only representative. The field `Strict_screen_feasible` records the default outcome. No absolute stereochemical interpretation attaches to the chosen mirror.

## Data comparison

The mixed 18-carbon core matches the [connectivity for PubChem CID 14980261](https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/cid/14980261/property/CanonicalSMILES,InChI,InChIKey,IUPACName/JSON) by an explicit bond bijection in `reports/cages.json`. Deleting the three two-carbon bridges leaves the iceane core described by [Balaban](https://doi.org/10.5562/cca2469). The SDF was read back with RDKit 2025.09.6, and its 18-carbon entry passed an additional connectivity match.

The deposited crystal is acid **9** from [Suzuki et al.](https://doi.org/10.1021/jo5003455). The [CIF](https://doi.org/10.1021/jo5003455.s002) remains external. The replay pins its SHA-256 and selects the `biscooh` data block. Use the exact printed-coordinate determinant for platform-independent sign comparison. Floating-point report fields can vary in the last digits.

```sh
curl -fsSL https://ndownloader.figshare.com/files/3950548 -o tmp/replay/acid9.cif
python3 -B validation/ring-chronology/check_dibarrelane_observation.py tmp/replay/acid9.cif > tmp/replay/dibarrelane.json
```

## Proof boundary

[HexagonCageResults.lean](../../../../TetraStereo/Combinatorics/HexagonCageResults.lean) rechecks 38 declarations across 98 project modules and imports [the earlier strip proofs](../../../../TetraStereo/Combinatorics/HexagonResults.lean). Lean 4.28.0 checks the axiom closure of the public theorems. Only propositional extensionality, classical choice and the quotient principle are allowed. The assertion list includes repeated checks at the entry points.

* [The five-site theorem](../../../../TetraStereo/Combinatorics/HexagonStripThreshold.lean) rules out the full prescription in three dimensions and gives all five releases. The greatest attainable minimum distance over all distinct sites, including bonded pairs, is 1/9 for either outer release and 1 for the other three.
* [The unbounded family](../../../../TetraStereo/Combinatorics/HexagonEmbedded.lean) uses L = 132(k + 2) steps per rail. The argument rules out every exact conjunction of tests on at most k recorded signs each. [The perturbation theorem](../../../../TetraStereo/Combinatorics/HexagonStability.lean) allows errors through (12L²)⁻² in each squared bond length and each local bond dot product, with a nonbonded minimum of 4/5. This bound shrinks as L grows.
* [The clearance theorem](../../../../TetraStereo/Combinatorics/HexagonClearance.lean) proves both necessity and attainment, including the two endpoints of the interval. [The stress theorem](../../../../TetraStereo/Combinatorics/HexagonStress.lean) treats the single subdivided tetrahedron and its sharp stability bound.
* [Spatial interpretation](../../../../TetraStereo/Combinatorics/HexagonOrbit.lean) proves a bijection between accepted masks and actual labelled embedded structures modulo translations and orientation-preserving linear isometries. The full prescription gives zero classes. Releasing signs 1 through 5 individually gives 2, 4, 4, 4 and 2 classes. The unrestricted count is 88. [Negative certificates](../../../../TetraStereo/Combinatorics/HexagonOrbitReject.lean) give exact coincidences or crossing points for all 40 rejected masks.
* [Graph input](../../../../TetraStereo/Combinatorics/HexagonCageComponent.lean) proves totality and correctness of the two decision procedures on a [connected covering component](../../../../TetraStereo/Combinatorics/HexagonFrameComponent.lean). The algorithm discovers a traversal. Extra bonds and signs remain in the final test. [The word theorem](../../../../TetraStereo/Combinatorics/HexagonCageSearch.lean) reads each bit back from the final positions. [The rigid motion theorem](../../../../TetraStereo/Combinatorics/HexagonCageMotion.lean) classifies the two senses of each feasible word and the single sense if a nonempty sign list is satisfiable. [The exact inventory](../../../../TetraStereo/Combinatorics/HexagonCageCount.lean) puts all labelled carbon structures modulo proper motions in bijection with a deduplicated list of measured words and senses.
* [Contact classification](../../../../TetraStereo/Combinatorics/HexagonCageBoat.lean) gives both directions of the third-arm criterion. [Shell completion](../../../../TetraStereo/Combinatorics/HexagonCageShell.lean) proves unique hydrogen positions, parenthood and four-ray occupancy. The [stronger exclusion theorem](../../../../TetraStereo/Combinatorics/HexagonHydrogenAnchored.lean) embeds an induced adamantane or 18-carbon cage containing all nine specified labels. It checks both edges and nonedges. [The boundary examples](../../../../TetraStereo/Combinatorics/HexagonHydrogenSharp.lean) and [the eleven-ring census](../../../../TetraStereo/Combinatorics/HexagonHydrogenCensus.lean) supply exact witnesses and the decomposition into iceane plus three bridges.

### Reading the solver

The Lean function [`HexagonCage.run`](../../../../TetraStereo/Combinatorics/HexagonCageAlgorithm.lean) takes a symmetric adjacency relation on a finite type, a complete list of labels, ordered determinant requests and a Boolean choosing the saturated model. A request (x,a,b,c) means that the ordered rays from x to a,b,c have positive determinant. Swap the last two labels for a negative request.

| Result | Meaning |
| --- | --- |
| `some true` | A spatial model exists. In saturated mode each such carbon placement has a unique parent-indexed set of caps. |
| `some false` | No model exists under the specified constraints. |
| `none` | The short-cycle test passed and the procedure found no valid traversal. Feasibility remains open. |

The last case is excluded on a connected covering component with at least two rings. A traversal may also succeed using a source whose sites were placed by several earlier rings. [The path count](../../../../TetraStereo/Combinatorics/HexagonFrameFind.lean) bounds the number of links after the first by the number n of labels. The algorithm tests a list of length 2^f for f unforced entries in carbon mode, and one placement in saturated mode. [Coordinate bounds](../../../../TetraStereo/Combinatorics/HexagonFrameWidth.lean) give an integer numerator of magnitude at most 60^k over 3^k for k ≤ n + 2, even on rejected branches.

The standalone note is included as a PDF. The finite inventory removes duplicates separately and can incur quadratic work in the candidate count. The runtime bound for feasibility applies to the decision procedure. Full runtime analysis, the free counts at other strip sizes, the all-length closed-strip argument and the crystal comparison remain separate from these kernel checks. The Python implementation and the Lean program are independent. No proof of equivalence between their source code is claimed.

## Checking Lean

The archive includes the combined 99-module plan, individual proof and regression logs, assertion locations and hashes in `checks/`. The eight [executable guards](../../../../TetraStereo/Combinatorics/HexagonCageReplay.lean) run in a separate build. They cover both screens on the two bicyclic inputs, a short-cycle rejection, an uncovered ring and a repeated ring with consistent and conflicting choices. These checks use the Lean evaluator. The proofs have no dependency on them.

Run `sha256sum --quiet -c checks/lean-sources.sha256` from the archive root to verify the Lean sources. Compiled-object hashes refer to the workstation cache. The archive omits that cache and external dependencies. Lake reported working-tree changes in cached dependencies. A fresh build against pristine dependencies has not been tested.

Use the [bounded build procedure](../../../../BUILDING.md) in a full checkout. Ensure Git sees all listed source paths. The recorded build used a temporary index for new files. Inspect the plans first.

```sh
python3 -B tools/build_lean_project_bounded.py --check --module TetraStereo.Combinatorics.HexagonCageResults
python3 -B tools/build_lean_project_bounded.py --check --module TetraStereo.Combinatorics.HexagonCageReplay
```

Each recorded build ran under a verified aggregate memory limit of 4 GiB with zero swap, including all descendants.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
