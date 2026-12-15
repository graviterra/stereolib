# Replay guide · Can every rational length test pass?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-design.zip) · [Study](README.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalDesignResults.lean)

Extract the ZIP into an empty directory and run the commands there. The archived paths refer to that directory. Recorded builds used the research checkout and its cache.

This is a focused research extract from TetraStereo. Start with [the three-length example](design-corner.md) and [the inverse design problem](README.md). The [six-site network](design-irrational.md) and [connected readout construction](design-angles.md) have separate derivations. A previous package, [signed-jump inverse and related results](../../packages/universal-binary.zip), is included for context.

The Lean proofs cover the general inverse criterion, selected records, arithmetic costs and online gate bounds, angular identities, the quantified scalar guard, the box threshold, and the degree and location of the single exception. Finite compiler assembly, complexity classifications and transfer from serialized scenes are written arguments. The replays check particular geometric candidates independently of the general proofs. The auxiliary sites and strict constraints are modeling choices.

## Replay without Lean

Use Python 3.11 or later with the standard library, from the root of a fresh extraction. These commands verify the manifest, run each test and regenerate the supplied scenes in a temporary directory. The examples record symbolic rows, with optional candidates. A failing candidate is intentional in the endpoint example. Each pair in **parameters** requires one additional ordinary length binding to a shared design coordinate.

~~~sh
set -eu
sha256sum -c --quiet SHA256SUMS
scratch=$(mktemp -d)
for f in validation/check_ring_*.py
do
  name=$(basename "$f" .py)
  python3 -B "$f" > "$scratch/$name.log"
  cmp "verification/$name.log" "$scratch/$name.log"
  cat "$scratch/$name.log"
done
echo '{"gates":[["const",1]],"x":[],"y":[]}' |
  python3 -B tools/ring_design_corner.py --hide 1 > "$scratch/hidden.json"
echo '{"gates":[["var"],["var"],["*",0,1]],"readouts":[[0,null],[1,null],[2,null]]}' |
  python3 -B tools/ring_angle_circuit.py --lift '[-1,1]' > "$scratch/parity.json"
python3 -B tools/ring_design_length.py 8 --letter E > "$scratch/degree-256.json"
python3 -B tools/ring_design_tolerance.py 1 --target 4 --letter E --lift 5 > "$scratch/endpoint.json"
echo '{"gates":[["var"],["var"],["*",1,1],["+",0,2]],"x":[0]}' |
  python3 -B tools/ring_design_forall.py --letter E --lift '["3/2",0]' > "$scratch/forall.json"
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
  --module TetraStereo.Combinatorics.UniversalDesignResults
```

There should be 294 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalDesignResults
  '
```

The focused plan (`verification/combined.plan` in the ZIP) and the 6,251-module inventory check (`verification/full.plan` in the ZIP) selected the same 294 modules. The combined incremental build (`verification/modules/UniversalDesignResults.log` in the ZIP) and cached recheck (`verification/recheck.log` in the ZIP) were run in the original checkout. The individual module logs include cached checks. The dependency check (`verification/dependencies.log` in the ZIP) records the external revisions. The 22 UniversalDesign files contain 162 kernel-authority checks including repeated checks in the combined target.
