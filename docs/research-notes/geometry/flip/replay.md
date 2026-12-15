# Replay guide · Which ring constraints can hold at the same time?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-flip.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Start with the [research note](README.md) and the [five-site experiment](shared-face.html). The HTML runs locally. The graph and its controls illustrate the example. The [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalFlipResults.lean) contains the formal checks.

In the extracted directory, verify the archived files before following the instructions.

```sh
sha256sum --quiet -c SHA256SUMS
```

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalFlipResults
```

There should be 173 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalFlipResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP) and run log (`verification/focused-build.log` in the ZIP) record the successful check under an aggregate 4 GiB memory cap with no swap. The local checkout path in the log is abbreviated to a dot. A temporary Git index provided 440 available project modules during planning. The 173 selected modules are all included here. Exactly 169 were cached in the final run. The seconds reported for the last module exclude the earlier proof builds. The note's package link points to this README inside the archive.

The 103 kernel-only checks cover the stated models. Free crossings and coincident sites are allowed unless explicitly excluded. No general experimental or nomenclature certification follows.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
