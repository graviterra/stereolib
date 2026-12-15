# Replay guide · Which local ring geometries fit together?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-path.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Start with the [research note](README.md) and the [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalPathResults.lean). The exact octagon and parabolic-cycle results and the general compatibility theorem have machine-checked proofs. The ideal tetrahedral family in Section 4.2 and the quantitative hydrogen estimate in Section 4.3 are written arguments. The note describes the different metrics and the origin of the eleven saved structures.

## Reproduce the audits

Use Python 3.10 or later with the standard library. Extract into a new directory and run from the archive root.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -B tools/ring_local_audit.py > local.json
cmp verification/local.json local.json
python3 -B tools/ring_resolution_audit.py --local-report local.json > resolution.json
cmp verification/resolution.json resolution.json
python3 -B tools/ring_product_audit.py > product.json
cmp verification/product.json product.json
python3 -B tools/ring_product_controls.py > controls.json
cmp verification/controls.json controls.json
python3 -B tools/ring_tetrahedral_audit.py > tetrahedral.json
cmp verification/tetrahedral.json tetrahedral.json
python3 -B tools/ring_tetrahedral_audit.py --case 4 12 --coordinates > ring72.json
python3 -B tools/ring_exchange_audit.py > exchange.json
cmp verification/exchange.json exchange.json
python3 -B tools/ring_exchange_audit.py --xyz > ring72.xyz
cmp verification/ring72.xyz ring72.xyz
```

Section 9 compares the two 216-atom frames (`verification/ring72.xyz` in the ZIP) using one hydrogen assignment per patch and then one common assignment. The exchange report (`verification/exchange.json` in the ZIP) lists four incompatible readings. The sharp general measurement counts are written proofs.

The local reconstruction report (`verification/local.json` in the ZIP) and product report (`verification/product.json` in the ZIP) use the same eleven integer frameworks. Compare tables in the former's three-hop certificate against tables allowing coincidences in the latter. Here all tables admit injective placements. The controls (`verification/controls.json` in the ZIP) include a case where these counts differ. The resolution report (`verification/resolution.json` in the ZIP) uses exact short readings with errors only on added pairs. The tetrahedral report (`verification/tetrahedral.json` in the ZIP) is a floating-point check. Its exported coordinates are in C–C bond lengths. Last-digit platform differences in this numerical test are possible.

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalPathResults
```

There should be 267 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalPathResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP) and run log (`verification/focused-build.log` in the ZIP) record the final check under an aggregate 4 GiB memory cap and no swap. The local checkout path in the log is abbreviated to a dot. A temporary Git index exposed 688 local project modules to the helper. It selected 267, all included here. The final invocation reused 266 and checked the combined target in 60 seconds. The 264 named kernel checks are separate from the 22 executable guards. This was an incremental build. The log duration of the final target excludes the earlier work of developing and checking its dependencies.

The archive contains no dependency cache. A reproduction from clean external revisions may differ from the existing working tree. The archive link in the note leads here inside the package.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
