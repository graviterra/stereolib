# Replay guide · How much room do six junctions need?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-hinges.zip) · [Study](README.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalHingeResults.lean)

Extract the ZIP into an empty directory and run the commands there. The archived paths refer to that directory. Recorded builds used the research checkout and its cache.

TetraStereo · Reproduction snapshot · 15 December 2026

[Rotate the cage offline](bridge-clearance.html) · [Sharp clearance theorem](six-junctions.md) · [General ring reductions](README.md) · [Proof index](../../../../TetraStereo/Combinatorics/UniversalHingeResults.lean)

All nine unit-arm bridges are required to bend, with absolute cosine error at most δ around −1/3. The exact least δ allowing all six junctions to remain at least one unit apart is (√178 − 13)/12. For the associated geometric extremum, the radius and width can be arbitrary positive real numbers. Contact radii for the private atoms, junction valence angles, energetic stability and nomenclature are outside this example.

## Check the computations

Run these commands in the extracted directory with Python 3.11 or later. Only the standard library is needed. The 19 tests passed under Python 3.14.4 and 3.11.15. Python 3.14.4 generated the saved JSON. Numerical illustrations can differ in the last digits across machines.

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B -m unittest validation.test_ring_hinge_audit validation.test_ring_subdivision_audit
python3 -B tools/ring_hinge_audit.py > hinge-default.json
python3 -B tools/ring_hinge_audit.py --sugars > hinge-sugars.json
python3 -B tools/ring_subdivision_audit.py --angular > hinge-angular.json
python3 -B tools/ring_subdivision_audit.py verification/k33.json --bridge-error 0 > hinge-k33-0.json
python3 -B tools/ring_subdivision_audit.py verification/k33.json --bridge-error 1/8 > hinge-k33-1_8.json
python3 -B tools/ring_subdivision_audit.py verification/k33.json --bridge-error 1/100000000 > hinge-k33-1_100000000.json
for item in default sugars angular k33-0 k33-1_8 k33-1_100000000
do
    cmp "hinge-$item.json" "verification/hinge-$item.json"
done
~~~

The K₃,₃ command above tests the bridge-angle problem with no prescribed minimum separation. For the exact clearance decision see [the seven executable checks](../../../../TetraStereo/Combinatorics/UniversalHingeCutoff.lean). The optional stress runs use independent counts. The elapsed time of the 100,000-edge example will vary. Node 24.14.0 was used for numerical checks of the interactive figure.

~~~sh
PYTHONPATH=. python3 -B verification/hinge-stress.py
PYTHONPATH=. python3 -B verification/subdivision-stress.py
node verification/test-bridge-final.cjs
~~~

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalHingeResults
```

There should be 150 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalHingeResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP), incremental build (`verification/focused-build.log` in the ZIP) and cached recheck (`verification/recheck.log` in the ZIP) come from the working tree with checkout paths shortened. A temporary index exposed 1,066 project modules. The independent plan (`verification/full-inventory.plan` in the ZIP) using 6,106 modules selected exactly the same 150 sources. The 72 UniversalHinge modules contain 311 kernel-authority checks including repeats and 24 executable guards. The extracted replay checks the plan, tests and saved outputs. The focused build used the existing Lean cache.
