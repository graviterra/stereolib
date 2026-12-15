# Replay guide · One geometry for every ring

[Geometry studies](../) · [Download the ZIP](../../packages/universal-geometry.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Read the [research note](README.md) or start at [UniversalResults.lean](../../../../TetraStereo/Combinatorics/UniversalResults.lean). The 134 selected project modules are included by stable import path. The archive also contains the associated [three-bridge drawing](overlap.html), original signed-step derivation (`docs/papers/ring-motion-manuscript/overlap-alkene.tex` in the ZIP) and the [C₁₄H₂₈ example](cyclotetradecane.sdf).

## Check the data

From the extracted root with Python 3.11 or later, these commands check the archive and regenerate the exact integer data and the two coordinate formats. No Lean or RDKit dependency is needed for this part.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B tools/export_cyclotetradecane.py --out tmp/geometry
diff -ru output/six-vertex-manuscript/universal-geometry/geometry tmp/geometry
```

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalResults
```

There should be 134 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalResults
  '
```

The original log (`verification/focused-build.log` in the ZIP) and plan (`verification/focused-build.plan` in the ZIP) record the local run. Cached entries refer to previously built modules in that workspace. The entry point checks the transitive axioms of 50 declarations. The executable checks in UniversalReplay, UniversalOverlapReplay and UniversalCensus are separate from the kernel theorems.

This is a development research package for specified geometric constraints. No empirical model calibration, source-panel approval, blanket physical existence or complete IUPAC naming claim is included.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
