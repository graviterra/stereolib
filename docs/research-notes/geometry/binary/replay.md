# Replay guide · What can a complete E/Z table recover?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-binary.zip) · [Study](README.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean)

Extract the ZIP into an empty directory and run the commands there. The archived paths refer to that directory. Recorded builds used the research checkout and its cache.

**TetraStereo · 15 December 2026 · focused reproduction archive**

There are two models in this archive. The first uses signed scalar jumps. The second uses Euclidean placements in three dimensions. Each has its own hypotheses and verification boundary.

### Signed jumps and hidden signs

* [Count recovery and inverse recognition](signed-inverse.md) develops the agreement identity, the inverse algorithm and the four-site census. [UniversalSupportCounts](../../../../TetraStereo/Combinatorics/UniversalSupportCounts.lean) proves the abstract counting and uniqueness theorems for additive systems closed under halving.
* [Counts after edge deletion](depth-twist.md) gives two failures of identification. [UniversalDepthTwist](../../../../TetraStereo/Combinatorics/UniversalDepthTwist.lean) proves switching and the ranks of the abstract visible blocks. Coding these blocks by jumps and the graph inverse algorithm are written proofs with computational checks.
* [The original eight jumps](../../../../validation/fixtures/ring-support-c68.json) are a synthetic geometric example. Its signed states describe step directions. The intermediate physical coordinates can change between models.

### Three-dimensional geometry

* [Three-page brief](ring-reconstruction-radius.pdf) and [one algebraic drawing for every query](README.md) explain the selected placement and the bound on Boolean gates for fixed compiled formulas. [UniversalBinaryResults](../../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean) collects the Lean results.
* [Displacement radius](reconstruction-radius.md), [bend certificates](angle-certificates.md) and [crystal replay](physical-cell.md) separate the signed test in Lean, written convex geometry and exact arithmetic in Python. To follow the links to the earlier work, extract [the preceding package](../../packages/universal-packing.zip) in another directory.
* Crystal data are from [R. W. Seidel and B. B. Koleva, β-Cyclodextrin 10.41-hydrate, Acta Cryst. E 65 (2009), o3162–o3163](https://journals.iucr.org/e/issues/2009/12/00/tk2569/). The input is the deposited CIF, with the selection described in the crystal note. This replay starts from reported positions. It does not solve a 77-atom elimination problem.
* The brief rendering script (`verification/brief.py` in the ZIP) is optional. It runs from the verification directory with ReportLab, NumPy and the system DejaVu fonts. The numerical checks below need only Python's standard library.

Neither model infers an equilibrium structure from a chemical name. A gate bound after compilation omits the cost of constructing the projections. The tests and mathematical results here carry no external chemical approval.

## Replay the numerical results

Extract to an empty directory. Use Bash, Python 3.11 or newer, sha256sum and cmp at the extraction root. The four signed replays check complete counts, inverse synthesis, the independent span census and deletion. The crystal checks include a deliberate upper-radius failure. At the upper radius one of 126 bend certificates ceases to certify. A separate explicit displacement supplies the upper bound.

~~~sh
set -euo pipefail
sha256sum -c --quiet SHA256SUMS
r=$(mktemp -d)
for x in depth_twist support_counts support_inverse support_spaces
do
  python3 -B "validation/check_ring_$x.py" > "$r/$x.json"
  cmp "$r/$x.json" "verification/check_ring_$x.json"
done
python3 -B -m unittest validation.test_ring_star_audit validation.test_ring_cell_audit validation.test_ring_bend_certificate
python3 -B tools/ring_cell_audit.py > "$r/cell.json"
python3 -B tools/ring_cell_audit.py --witness > "$r/host.json"
python3 -B tools/ring_star_audit.py "$r/host.json" > "$r/star.json"
triples=output/six-vertex-manuscript/universal-binary/bends.json
python3 -B tools/ring_bend_certificate.py --verify "$triples" > "$r/low.json"
rc=0
python3 -B tools/ring_bend_certificate.py --verify "$triples" --radius 0.1127091113 > "$r/high.json" || rc=$?
test "$rc" = 1
for x in cell host star low high
do
  cmp "$r/$x.json" "verification/binary-$x.json"
done
echo "All reports matched. New copies are in $r"
~~~

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalBinaryResults --module TetraStereo.Combinatorics.UniversalDepthTwist --module TetraStereo.Combinatorics.UniversalSupportCounts
```

There should be 261 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

## Check the proofs

Read [the build rules](../../../../BUILDING.md) first. The original environment used Lean 4.28.0, the existing project cache and Lake dependency checkouts. The toolchain, dependencies, build cache and external package sources are not included. The pinned revisions are in the Lake manifest. Lake emitted local-change warnings under the temporary Git index. A separate check using the dependencies’ own indexes found clean trees at their pinned revisions. A fresh installation may require downloading dependencies and prebuilt mathlib artifacts. If the host cannot enforce a process-tree memory limit, stop after inspecting the plan. Do not run an umbrella build.

The following Linux example uses a user systemd session with cgroup v2 and checks the enforced limits before invoking the bounded helper.

```sh
systemd-run --user --scope --property=MemoryMax=4G --property=MemorySwapMax=0 \
  bash -ec '
    group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
    test "$(cat "$group/memory.max")" = 4294967296
    test "$(cat "$group/memory.swap.max")" = 0
    exec python3 -B tools/build_lean_project_bounded.py \
      --module TetraStereo.Combinatorics.UniversalBinaryResults --module TetraStereo.Combinatorics.UniversalDepthTwist --module TetraStereo.Combinatorics.UniversalSupportCounts
  '
```

The combined plan (`verification/combined.plan` in the ZIP) and bounded recheck (`verification/combined.log` in the ZIP) select 261 project modules. Earlier incremental (`verification/focused-build.log` in the ZIP) and cached (`verification/recheck.log` in the ZIP) checks selected 259 modules for the binary and geometric results, with the same selection in the larger inventory (`verification/full-inventory.plan` in the ZIP). The separate sign switching (`verification/UniversalDepthTwist.log` in the ZIP) and support-count (`verification/UniversalSupportCounts.log` in the ZIP) builds each selected two modules including the common kernel command. The archive includes the dependency audit (`verification/dependencies.log` in the ZIP) and test log (`verification/binary-tests.log` in the ZIP). The combined invocation reused cached objects and checked its selected closure against the archive. No umbrella build was run.
