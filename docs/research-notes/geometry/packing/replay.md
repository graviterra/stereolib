# Replay guide · What changes when all fifteen sites need room?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-packing.zip) · [Study](README.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean)

Extract the ZIP into an empty directory and run the commands there. The archived paths refer to that directory. Recorded builds used the research checkout and its cache.

TetraStereo · Research snapshot · 15 December 2026

[The fifteen-site problem](README.md) · [Force and reconstruction](force-and-reconstruction.md) · [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalPackingResults.lean)

Giving every site unit clearance more than doubles the sharp error for nine bridge bends, from 0.02847200534… to 0.06028613253… in cosine units. The earlier six-junction theorem and its interactive figure are in the [previous self-contained package](../../packages/universal-hinges.zip). Requiring all eighteen junction bends as well puts the optimum between 0.15319008993 and 0.29826385222. Only the lower endpoint of this latter bracket is proved as a necessary condition in Lean. The upper value comes from a certified local optimum. The exact global optimum for all bends is unknown.

A separate theorem covers any finite simple graph drawn at distinct points in three dimensions. Every generic height order is regular exactly when every symmetric load has the same convex hull of nonzero net forces as of loaded endpoints, taking the hulls of **site positions**. The local test and witness construction are explained in the force note. All claims refer to the specified geometry. No energy model, empirical validation or IUPAC assignment is implied.

## Check the computations

From the extracted root, run this Bash block with Python 3.11 or newer. The five test modules use the standard library. The following commands also compare all eight saved calculations byte for byte. The last demo is an intentional local obstruction.

~~~sh
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
python3 -B -m unittest validation.test_ring_packing_audit validation.test_ring_packing_lower validation.test_ring_packing_upper validation.test_ring_packing_local validation.test_ring_star_audit
d=docs/papers/ring-motion-manuscript/packing
for suffix in '' '-all-angles'; do
  python3 -B tools/ring_packing_audit.py "$d/k33$suffix.json" | diff - "verification/packing-audit$suffix.log"
done
for check in lower upper local; do
  python3 -B "tools/ring_packing_$check.py" | diff - "verification/packing-$check.log"
done
for demo in cube sheared shared; do
  python3 -B tools/ring_star_audit.py --demo "$demo" | diff - "verification/packing-$demo.log"
done
~~~

Read the [geometric reduction](packing/lower.md), [attainment](packing/upper.md) and [local proof](packing/local.md) alongside the replays. Interval and rational calculations verify the numerical bounds inside written proofs. Neither a passing script nor a Lean result conditional on a contact pattern proves the entire global reduction by itself.


## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalPackingResults
```

There should be 168 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalPackingResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP), incremental build (`verification/focused-build.log` in the ZIP) and cached recheck (`verification/recheck.log` in the ZIP) use 168 selected project modules. The temporary index contained 1,124 modules. A separate plan (`verification/full-inventory.plan` in the ZIP) containing 6,164 project modules selected the identical set. The 58 UniversalPacking sources contain 234 kernel-authority checks including repeats. See the dependency check (`verification/dependencies.log` in the ZIP) and focused test log (`verification/packing-tests.log` in the ZIP). The two arithmetic cost models in the notes do not measure wall time or bit complexity.
