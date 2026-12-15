# Replay guide · Can three distances identify a chair?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-noise.zip) · [Study](README.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalNoiseResults.lean)

Extract the ZIP into an empty directory and run the commands there. The archived paths refer to that directory. Recorded builds used the research checkout and its cache.

Research snapshot · TetraStereo · 15 December 2026

Read [the inverse problem and measurement error](README.md) and [the tensor connection](noisy-cuts.md). The [proof entry point](../../../../TetraStereo/Combinatorics/UniversalNoiseResults.lean) links the six-ring results to [arbitrary systems of explicit spatial constraints](../../../../TetraStereo/Combinatorics/UniversalNoiseStereo.lean).

The analytic inverse assumes a common edge length and a common angle above 60°. The angle and length may be unknown. Exact agreement with three chords alone cannot establish that a measured ring meets the model. The numerical controls are force-field predictions. Assignment of ligand priorities and experimental stability remain separate.

## Replay

Run in the extracted directory with Python 3.10 or later. The standard library suffices for the saved checks. We used Python 3.14.4 for the reference JSON and also ran the 13 tests on Python 3.11.15.

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B validation/test_ring_chair_audit.py
python3 -B validation/test_ring_chord_inverse.py
python3 -B tools/ring_chair_audit.py --steps 500 > frames.json
python3 -B tools/ring_chord_inverse.py > inverse.json
python3 -B tools/ring_chord_inverse.py --chair-report verification/noise-controls.json > heldout.json
for item in frames inverse heldout
do
  cmp "verification/noise-$item.json" "$item.json"
done
~~~

Ideal frames (`verification/noise-frames.json` in the ZIP) and inverse brackets (`verification/noise-inverse.json` in the ZIP) test the geometric implementations. The four force-field controls (`verification/noise-controls.json` in the ZIP) retain the carbon coordinates and the held-out comparison (`verification/noise-heldout.json` in the ZIP) reports both estimators. The decimal approximations and optimization results can vary across platforms. To generate fresh controls in an environment with RDKit, run the following. The saved run used RDKit 2025.09.6 on Python 3.11.15.

~~~sh
python3 -B tools/ring_chair_audit.py --rdkit --q 8/3 > controls.json
python3 -B tools/ring_chord_inverse.py --chair-report controls.json
~~~

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalNoiseResults
```

There should be 230 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalNoiseResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP), incremental build (`verification/focused-build.log` in the ZIP) and cached recheck (`verification/recheck.log` in the ZIP) come from the development tree with checkout paths shortened. A temporary Git index exposed 962 modules. The independent plan (`verification/full-inventory.plan` in the ZIP) using 6,002 project modules selected the same 230 sources. The 42 UniversalNoise files contain 296 kernel-authority checks including repeats, plus 22 executable guards. Verification used the existing project cache. The extraction check compares the selected dependency set and replays the Python checks. It does not recompile the project from scratch.
