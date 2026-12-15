# Replay guide · How much must one arm remember?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-orbits.zip) · [Study](README.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalOrbitResults.lean)

Extract the ZIP into an empty directory and run the commands there. The archived paths refer to that directory. Recorded builds used the research checkout and its cache.

Research snapshot · TetraStereo · 15 December 2026

Read [continuation and cut rank](continuation-rank.md) and [shape and handedness](README.md). The [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalOrbitResults.lean) links the costed [table compiler](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorProgram.lean) to general decision results and the normalized [five-site ring](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorSummary.lean). The [two-sided bound](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorReject.lean) allows arbitrary endpoint choices. The [half-open cases](../../../../TetraStereo/Combinatorics/UniversalOrbitTensorHalfOpen.lean) need continuum many certificates of each answer.

These are results for declared geometric observations. Neither stability of an actual compound nor IUPAC completeness follows. The ordinary shorter-row and out-of-plane lower-bound arguments have different proof status, as detailed in the notes.

## Replay the independent finite experiments

Run in the extracted directory with Python 3.10 or later and standard shell utilities. The saved runs used Python 3.14.4. The audit scripts use only the standard library. The rank example uses exact fractions and tests all input pairs with both endpoint conventions. Its probes avoid the moving endpoint. The proof supplies the boundary and continuum claims.

```sh
sha256sum -c --quiet SHA256SUMS
for item in continuation orbit polynomial
do
  python3 -B "validation/test_ring_${item}_audit.py"
  python3 -B "tools/ring_${item}_audit.py" > "$item.json"
  cmp "verification/audit-$item.json" "$item.json"
done
for size in 16 64
do
  python3 -B tools/ring_continuation_audit.py --size "$size" --epsilon 1e-100 > "$size.json"
  cmp "verification/audit-$size.json" "$size.json"
done
```

The 8-row example (`verification/audit-continuation.json` in the ZIP) gives the exact slopes. The 64-row example (`verification/audit-64.json` in the ZIP) accepts 2,080 of the 4,096 tested pairs. The component examples (`verification/audit-orbit.json` in the ZIP) include checkable obstruction walks and a sign assignment. The polynomial experiment (`verification/audit-polynomial.json` in the ZIP) is an independent test of the reduced row. It does not run the Lean elimination program.

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalOrbitResults
```

There should be 347 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalOrbitResults
  '
```

The plan (`verification/focused-build.plan` in the ZIP), incremental build (`verification/focused-build.log` in the ZIP) and cached recheck (`verification/recheck.log` in the ZIP) come from the development tree with checkout paths shortened. The temporary Git index exposed 919 project modules. The focused dependency closure selected 347. All selected Lean sources are included. The 111 UniversalOrbit modules here contain 843 kernel-authority checks, counting repeated assertions, and 20 executable guards. The build used the local cache. We checked the extracted dependency plan and replayed the independent experiments without a clean recompilation.
