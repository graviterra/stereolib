# Replay guide · Which tests certify closure throughout an interval?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-guard.zip) · [Study](README.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalGuardResults.lean)

Extract the ZIP into an empty directory and run the commands there. The archived paths refer to that directory. Recorded builds used the research checkout and its cache.

TetraStereo · 15 December 2026

Start with [the overview](README.md), [the geometry](guard-bridge.md) and [the number-base result](guard-precision.md). The [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalGuardResults.lean) collects the main theorems. The [preceding inverse-design archive](../../packages/universal-design.zip) contains the earlier examples cited in the notes.

All examples use exact, supplied relations on labeled sites. No molecule, energy model or IUPAC rule was inferred. The spatial proof in Lean establishes the cube family for sufficiently large indices. The separate enclosure replay certifies explicit sufficiency from 3 for the basic model and 73 with the extra screen, using the exact construction identities. The decimal results are about exact grids on the resulting critical curve. The Python code and its serialization are checked by tests. Lean verifies the mathematical algorithms.

## Replay without Lean

Use Bash and Python 3.11 or later with the standard library. In the extracted directory run the following commands. The seven replays and eight examples are compared byte for byte.

~~~sh
set -euo pipefail
sha256sum -c --quiet SHA256SUMS
scratch=$(mktemp -d)
for f in validation/check_ring_*.py
do
  name=$(basename "$f" .py)
  python3 -B "$f" | tee "$scratch/$name.log"
  cmp "verification/$name.log" "$scratch/$name.log"
done
python3 -B tools/ring_fan_gap.py --cage --both --squared 3/2 3/2 > "$scratch/fan.json"
python3 -B tools/ring_square_bridge.py --screen --length gap > "$scratch/bridge.json"
python3 -B tools/ring_cube_interval.py 3 > "$scratch/basic.json"
python3 -B tools/ring_cube_interval.py 73 --pucker > "$scratch/pucker.json"
python3 -B tools/ring_cube_interval.py 1000 --interval 999/1000 999001/1000000 > "$scratch/cross.json"
python3 -B tools/ring_cube_interval.py 1000 --words 100 > "$scratch/cluster.json"
python3 -B tools/ring_cube_precision.py 1494 --show > "$scratch/decimal-1494.json"
python3 -B validation/check_ring_cube_radix.py --show > "$scratch/decimal-340.json"
for f in examples/*.json
do
  cmp "$f" "$scratch/$(basename "$f")"
done
~~~

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalGuardResults
```

There should be 305 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

## Check the proofs

Read [the build rules](../../../../BUILDING.md) first. The original environment used Lean 4.28.0, the existing project cache and Lake dependency checkouts. The toolchain, dependencies, build cache and external package sources are not included. The pinned revisions are in the Lake manifest. Lake emitted local-change warnings under the temporary Git index. A separate check using the dependencies’ own indexes found clean tracked files at their pinned revisions. A fresh installation may require downloading dependencies and prebuilt mathlib artifacts. If the host cannot enforce a process-tree memory limit, stop after inspecting the plan. Do not run an umbrella build.

The following Linux example uses a user systemd session with cgroup v2 and checks the enforced limits before invoking the bounded helper.

```sh
systemd-run --user --scope --property=MemoryMax=4G --property=MemorySwapMax=0 \
  bash -ec '
    group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
    test "$(cat "$group/memory.max")" = 4294967296
    test "$(cat "$group/memory.swap.max")" = 0
    exec python3 -B tools/build_lean_project_bounded.py \
      --module TetraStereo.Combinatorics.UniversalGuardResults
  '
```

The focused plan (`verification/combined.plan` in the ZIP) and full inventory check (`verification/full.plan` in the ZIP) selected the same 305 modules out of 1,241 and 6,281 project modules respectively. The combined incremental build (`verification/modules/UniversalGuardResults.log` in the ZIP) and cached recheck (`verification/recheck.log` in the ZIP) were run in the original checkout. The 30 UniversalGuard files contain 174 kernel-authority checks, including repeats in the entry point. The dependency check (`verification/dependencies.log` in the ZIP) records the external revisions. Build logs include cached results. The archive omits all object files.
