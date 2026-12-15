# Replay guide · How many distances determine a ring system?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-plane.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Start with the [research note](README.md) and the [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalPlaneResults.lean). For a feasible labelled framework with three noncollinear complete rows, the graph of the off-plane profiles determines the ambiguity. Additional sites with just three readings to other sites can encode a different problem. The note details the assumptions and the origin of all eleven fixtures.

## Reproduce the audits

Extract into a new directory. These two independent programs use Python 3.10 or later and the standard library. From the archive root run

```bash
sha256sum --quiet -c SHA256SUMS
python3 -B tools/ring_profile_audit.py --certify-design > designs.json
cmp verification/profiles.json designs.json
python3 -B tools/ring_hub_audit.py > counts.json
cmp verification/audit.json counts.json
python3 -B tools/ring_hub_audit.py --input verification/example.json > instance.json
cmp verification/graph.json instance.json
```

[Reconstruction](../../../../tools/ring_profile_audit.py) verifies all pairs of each of 29 designs. Its report (`verification/profiles.json` in the ZIP) lists zero-based anchors, component representatives, additional readings, packing certificates and source digests. The optional design certificate checks every triple by testing normalized plane normals and row uniqueness. These conditions are checked after decoding. The host uses Euclidean distances of the stored scaled fractional triples. See the note for the metric limitation.

[The hub audit](../../../../tools/ring_hub_audit.py) checks all ordered ordinary one- and two-clause formulas on two variables. The summary (`verification/audit.json` in the ZIP) includes the integer sphere intersections. The example input (`verification/example.json` in the ZIP) has signed one-based literals and an optional assignment. Its output (`verification/graph.json` in the ZIP) gives zero-based measurements and, with the supplied satisfying assignment, a scaled integer placement. Each measurement specifies a squared distance. Listed pairs need not be bonds.

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalPlaneResults
```

There should be 246 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalPlaneResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP) and run log (`verification/focused-build.log` in the ZIP) record the final check under an aggregate 4 GiB memory cap and no swap. The local checkout path in the log is abbreviated to a dot. A temporary Git index exposed 632 local project modules to the helper. It selected 246, all included here. The final invocation reused 245 and rebuilt the combined target in 46 seconds. Its 141 named kernel checks are separate from the executable replays of 20 irrational completion cases and 20 interval and optimizer guards. This was an incremental build. The log duration of the final target excludes the earlier work of developing and checking its dependencies.

The archive contains no dependency cache. A reproduction from clean external revisions may differ from the existing working tree. The archive link in the note leads here inside the package.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
