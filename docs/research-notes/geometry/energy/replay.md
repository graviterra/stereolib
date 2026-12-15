# Replay guide · When can a ring change shape?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-energy.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Open the [interactive four-membered ring](clearance.html) locally or read the [research note](README.md). The interactive case uses exact comparisons in hundredths for the controls. The plotted coordinates and sampled curves are numerical illustrations. The proofs apply at every real threshold.

## What to inspect

* [UniversalEnergyResults](../../../../TetraStereo/Combinatorics/UniversalEnergyResults.lean) lists the 62 top-level checks.
* [Cell.motion_iff](../../../../TetraStereo/Combinatorics/UniversalCellMotion.lean) eliminates a path quantifier and leaves all parameters free.
* [Cell.barrier_dichotomy](../../../../TetraStereo/Combinatorics/UniversalCellLandscape.lean) describes the finite set of absolute barrier heights strictly above both endpoint energies for arbitrary real endpoints. [Cell.finite_rises](../../../../TetraStereo/Combinatorics/UniversalCellRises.lean) concerns directed rises between local minima.
* [Ring reports](../../../../TetraStereo/Combinatorics/UniversalCellRings.lean), [algebraic codes](../../../../TetraStereo/Combinatorics/UniversalCellRingLandscape.lean) and [direct checks](../../../../TetraStereo/Combinatorics/UniversalCellDirect.lean) give separate interfaces and arithmetic work recurrences.
* [The two-parameter law](../../../../TetraStereo/Combinatorics/UniversalCellHingeSymbolic.lean) connects the interactive example to the symbolic solver.

The archive preserves source paths. Its copy of the note redirects the package link here and the older geometry link to a separate embedded ZIP. The version in the repository links directly to the companion note.

## Check the inputs

From the extracted root, Python 3.11 or later suffices for the exact geometry export.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B tools/export_cyclotetradecane.py --out tmp/geometry
diff -ru output/six-vertex-manuscript/universal-geometry/geometry tmp/geometry
```

The optional [numerical replay](../../../../validation/ring-chronology/check_c14_energy.py) used Python 3.12.15, NumPy 2.5.5 and RDKit 2025.09.6. Floating-point reproduction is environment-dependent. The [saved data](c14-energy.json) include the optimized coordinates, score table, tolerances and diagnostics.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B \
  validation/ring-chronology/check_c14_energy.py --out tmp/energy.json
cmp tmp/energy.json output/six-vertex-manuscript/universal-energy/c14-energy.json
```

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalEnergyResults
```

There should be 239 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

## Check the proofs

Read [the build rules](../../../../BUILDING.md) first. The original environment used Lean 4.28.0, the existing project cache and Lake dependency checkouts. The toolchain, dependencies, build cache and external package sources are not included. The pinned revisions are in the Lake manifest. Lake reported local changes in existing dependency checkouts. A fresh installation may require downloading dependencies and prebuilt mathlib artifacts. If the host cannot enforce a process-tree memory limit, stop after inspecting the plan. Do not run an umbrella build.

The following Linux example uses a user systemd session with cgroup v2 and checks the enforced limits before invoking the bounded helper.

```sh
systemd-run --user --scope --property=MemoryMax=4G --property=MemorySwapMax=0 \
  bash -ec '
    group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
    test "$(cat "$group/memory.max")" = 4294967296
    test "$(cat "$group/memory.swap.max")" = 0
    exec python3 -B tools/build_lean_project_bounded.py \
      --module TetraStereo.Combinatorics.UniversalEnergyResults
  '
```

The verified run (`verification/focused-build.log` in the ZIP) and plan (`verification/focused-build.plan` in the ZIP) record the final local check. Some modules were reused from the existing project cache. The first integration (`verification/first-build.log` in the ZIP) predates the polynomial shortcut, final six guards and inclusion of the exact carbon and hydrogen source modules. The entry point imports 239 selected project modules counting itself. The 88 guards in the 148 cell, energy, potential and shape files are separate from the kernel authority checks. The tests include proved specializations. A full unrestricted ring calculation with the generic compiler has not been benchmarked.

## Reading the resource evidence

The initial compact probe (`verification/before/stages.log` in the ZIP) recorded monotonic milliseconds up to the packing tests. The corresponding resource log (`verification/before/resources.log` in the ZIP) records the 8 GiB memory failure during the walk. After the equality-substitution change the revised probe (`verification/after/optimized.log` in the ZIP) reached both verdicts. The resource summary (`verification/after/optimized.resources` in the ZIP) covers its entire bounded invocation including build work. The old and new probes differ in their instrumented packing and walk routines. These observations document a failure mode and a regression check without implying a general speedup factor.

Probe commands and alternate sources use a .txt suffix to keep them outside the proof plan. They are historical records of the local layout. Use the passing [compact regression tests](../../../../TetraStereo/Combinatorics/UniversalEnergyTrial.lean) and [direct evaluator](../../../../TetraStereo/Combinatorics/UniversalCellDirect.lean) for verification. A separate empty-placement test (`verification/before/direct-empty.log` in the ZIP) exhausted its 4 GiB scope before the polynomial shortcut. The same three guards now pass.

This is a development research package. It concerns specified geometric and energy constraints. No source-panel approval, empirical energy calibration, universal physical existence or complete naming claim follows.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
