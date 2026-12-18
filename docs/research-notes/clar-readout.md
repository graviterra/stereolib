# What the Lean proofs establish

[Read the 17-page manuscript](https://github.com/graviterra/mathematics/blob/main/preprints/clar-readout/2026-12-17/manuscript.pdf) · [All source files](https://github.com/graviterra/mathematics/tree/main/preprints/clar-readout/2026-12-17) · [Start in Lean](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarReadings.lean)

The result concerns a mathematical spin model. A drawing is a perfect matching. Each selected bond carries a singlet. A state may be a coherent superposition of drawings. The observations are exact joint probabilities, with the sites labelled. Predictions for a prepared molecule would require a physical model and evidence beyond these proofs.

## Two experiments on exactly the same graph

The [contrast theorem](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarLaw.lean) uses a single 50-site adjacency table for both experiments. With independent X or Z choices the largest ambiguity is **128 pure rays**. A family that large can be mutually orthogonal. With Z everywhere, even three drawings support a whole circle of distinct rays giving identical probabilities. For the 28-site patch the two-axis maximum is **16**.

The proof of orthogonality uses a different construction from the simplest count witness. On a single alternating loop the two real drawings generally have nonzero overlap. Simply giving one of them coefficient ±i produces equal readings but leaves nonzero overlap. The formal proof instead finds a vector whose bilinear self-pairing vanishes. It and its complex conjugate are then orthogonal in the Hermitian inner product.

## Reading the proof

All names below are in `TetraStereo.Clar` unless indicated otherwise. Module links point to the Stereolib working tree. The mathematics package contains the same sources with checksums.

| Source | Formal content |
|---|---|
| [Fiber](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarFiber.lean) | Three probe values determine each quadratic intensity. Unique factorization, normalized at a nonzero corner, gives exactly two choices per nonreal prime and one per real prime. |
| [Stripes](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarStripes.lean) | A finite honeycomb chart allows missing edges. For each occupied edge two strings isolate its matching and differ precisely at its endpoints. |
| [Packing](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarPacking.lean) · [Cube](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarCube.lean) | Each nonreal factor requires an internal change of matching in a separate region. Conversely, simultaneous changes construct an indistinguishable family by exchanging choices in pairs of terms. |
| [Budget](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarBudget.lean) · [Examples](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarExamples.lean) | Short non-backtracking walks certify the universal upper bounds on both patches. Explicit permutations attain the bounds by simultaneous alternating six-cycles. |
| [Readout](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarReadout.lean) | The projective statement includes all joint X/Z outcomes, including negative X results. It allows arbitrary nonzero input normalization. |
| [Span](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarSpan.lean) · [Orthogonal](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarOrthogonal.lean) | Every pure competitor is in the matching span. For every attained fiber size there exists an orthogonal family of that size with common data. Its readings may differ from the starting fiber's readings. |
| [Law](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarLaw.lean) | `sharp` proves the general packing law. `clar_law` states the general Clar corollary with an explicit graph premise. `benzo`, `fifty` and `contrast` discharge the bounds for the two concrete graphs. |
| [Circle](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarCircle.lean) · [Readings](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarReadings.lean) | Three checked permutations give the circle. Conditioning on the other 48 stored bits being zero, the probability of two positive X outcomes at R8 and L10 is (1 − cos θ)/4. |
| [Inertia](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarInertia.lean) · [Threshold](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolClarThreshold.lean) | A minimum count of imaginary Pauli factors gives a positive scalar compression. Applying the same argument to the negative gives the other sign. `Inertia.threshold` proves both bounds in the weighted logical table model. |
| [ResonancePhase](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolResonancePhase.lean) | The separate real one-axis recovery argument assumes injective coding and a triangular incidence table. |

### Coordinates and hypotheses

A signed bit swap on the right sends a singlet to an equality tensor up to a common factor. It relabels the two measurement outcomes on those sites. In this convention a corner amplitude is the sum of coefficients of compatible drawings. A multiaffine polynomial represents the state. Its corner values determine it. For each site, the local probe is ((1−t)/2, (1+t)/2). Values −1 and 1 select the Z outcomes. Zero selects X+ and the half difference of the endpoint evaluations selects X−, up to known normalization. The Born probabilities divide by the total squared amplitude and multiply by two per X site.

A packing consists of disjoint site sets, each internally matched by a common reference and admitting a different internal matching. A nontrivial component of the symmetric difference supplies an alternating cycle. The converse uses one cycle per region. Six-cycles are represented by a tag on exactly three right sites for each region, with a permutation that moves all three. In a honeycomb these cycles are hexagons.

For general solid hexagonal systems the implication from the maximum packing size to the Clar number is the external graph input `SextetBound`. See [Zhou and Zhang, Theorems 1.3, 1.4 and 3.1](https://match.pmf.kg.ac.rs/electronic_versions/Match74/n1/match74n1_161-174.pdf). Its general graph proof is outside this Lean package. Neither numerical result needs that premise. On 28 sites a switch costs at least 4 out of a total price of 18. On 50 sites it costs at least 10 out of 78. Both lower witnesses use actual six-cycles.

In the rank result, the letters I, X, Y and Z cost 0, 2, 3 and 2. `RankBound` asks for a Gram factor with at most the specified column budget for each indicated compression. The lower witnesses are unnormalized pairs of equal mass built from cat states and correlated Y signs. The physical reduction from all marginals to these logical costs, the six-spin parent kernel and leakage argument, and the real-target theorem are developed in the manuscript. The Lean endpoint concerns the logical coefficient model. Other manuscript-only arguments include the straight-strip characterization, the general one-axis finiteness criterion and generic recovery. The matching census, the 398-column graph calculation and the 62-dimensional minor are independent Python checks.

## Recheck the proofs

Use the [Stereolib bounded build guide](https://github.com/graviterra/stereolib/blob/main/BUILDING.md) with the pinned Lean 4.28.0 and Mathlib revisions. In a Stereolib checkout inspect the exact closure first.

~~~sh
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalMolClarReadings
~~~

The released selection contains 16 files including KernelOnly. On Linux with the user systemd manager and cgroup memory controller enforcing the limits, the focused command is

~~~sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -p RuntimeMaxSec=20min \
  python3 -B tools/build_lean_project_bounded.py \
  --module TetraStereo.Combinatorics.UniversalMolClarReadings
~~~

Use an effective aggregate process-tree limit. If unavailable, stop after inspection. The public replay used a fresh project build directory, locally cached external dependencies and two bounded passes, with the final entry importing the previously built targets. The 15 new modules contain 57 `assert_kernel_only` commands. These inspect transitive dependencies and allow only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. They are checks on declarations, not a count of independent results. As negative controls, a separate disposable replay rejected raising the walk targets to 5 and 11 and substituting Q into P's inverse certificate.

The draft and proofs were developed with AI assistance. The release records kernel checking and reproducible computations. Historical priority, independent review and experimental validation remain open.
