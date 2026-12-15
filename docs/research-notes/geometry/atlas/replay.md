# Replay guide · When do local ring geometries fit one structure?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-atlas.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Read the [research note](README.md) and [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalAtlasResults.lean). The five-site criterion concerns one common completed table and one set of orientation signs. The general solver can require real elimination.

## Replay the coordinate audit

Extract to a fresh directory. From its root, use Bash and Python 3.10 or later.

```bash
sha256sum --quiet -c SHA256SUMS
base=output/six-vertex-manuscript/all-views/chemistry/structures
inputs=("$base"/{linear-12,linear-12-b,branched-12,branched-12-b}-{full,heavy}-input.json "$base"/cyclodextrin-host-input.json)
python3 -B tools/ring_atlas_audit.py "${inputs[@]}" > replay.json
cmp verification/audit.json replay.json
```

The reference report (`verification/audit.json` in the ZIP) records input digests and zero-based atom indices. The [script](../../../../tools/ring_atlas_audit.py) uses the Python standard library. It queries distinct unordered pairs in selected rows, reconstructs the table, compares every pair with the supplied coordinates and verifies determinant products. Sign counts are conditional on the stored geometry.

The nine inputs come from the earlier all-views study. The synthetic glucan coordinates use integer units of 0.0001 Å. Two branched SDF collections are included to check the element labels in their first records. SDF serials are one-based. The host uses scaled fractional coordinates of the major positions in [Seidel and Koleva, 2009](https://doi.org/10.1107/S160053680904865X). See the note for limits on metric interpretation. Residue linkage lists accompany the data.

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalAtlasResults
```

There should be 209 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalAtlasResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP) and run log (`verification/focused-build.log` in the ZIP) record the final check under an aggregate 4 GiB memory cap and no swap. The local checkout path in the log is abbreviated to a dot. A temporary Git index exposed 576 local project modules to the helper. It selected 209, all included here. The final invocation reused 207 and rebuilt two. The last target took 33 seconds. Its 93 kernel checks cover named results. The 25 executable guards are separate examples. This was an incremental build.

The archive contains no dependency cache. A reproduction from clean external revisions may differ from the existing working tree. The archive link in the note leads here inside the package.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
