# Replay guide · When can one ring geometry represent every feasible parity pattern?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-contacts.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Read the [research note](README.md) and the [Lean results](../../../../TetraStereo/Combinatorics/UniversalContactResults.lean). These theorems concern parameters observed by closed bands and labelled spatial fans with one shared frame. The archive contains the exact verification closure and a separate [rational audit](../../../../tools/ring_contact_audit.py).

Extract to a fresh directory and check the contents.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B tools/ring_contact_audit.py 0 142857
python3 -B tools/ring_contact_audit.py 20000 142857
python3 -B tools/ring_contact_audit.py 10000 1729
```

Each run includes the 19 fixed cases. The two seeded runs together contain 30,000 random draws. The archived fixed (`verification/run-0.txt` in the ZIP), first seeded (`verification/run-20000.txt` in the ZIP) and second seeded (`verification/run-10000.txt` in the ZIP) outputs support comparison. The runs check ordinary contact feasibility and path components. Distinct-site feasibility and motion have separate Lean proofs and kernel replays.

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalContactResults
```

There should be 147 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalContactResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP) and run log (`verification/focused-build.log` in the ZIP) record the final check under an aggregate 4 GiB memory cap and no swap. The local checkout path in the log is abbreviated to a dot. Of 516 modules visible through the temporary index, 147 were selected, all included here. The final invocation reused 139 cached modules and rebuilt eight. Its last target took 29 seconds. The 77 assertions in that target recheck named results from the preceding modules. This was an incremental build.

The archive contains no dependency cache. A reproduction from clean external revisions may differ from the existing working tree. The archive link in the note leads here inside the package.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
