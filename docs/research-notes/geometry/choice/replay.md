# Replay guide · When three dimensions determine a missing distance

[Geometry studies](../) · [Download the ZIP](../../packages/universal-choice.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Read the [research note](README.md) and [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalChoiceResults.lean). The decisive six-site calculation is [here](../../../../TetraStereo/Combinatorics/UniversalChoiceProbeSharp.lean). A fourth dimension changes the answer as proved [here](../../../../TetraStereo/Combinatorics/UniversalChoiceProbeDual.lean).

## Check positive witnesses with the Python standard library

Run in this directory. Use Python 3.10 or later. The tested interpreter was 3.14.4. Each saved request is separate from its report. The verifier checks the request identity, the algebraic coordinates, every predicate, injectivity and any supplied reduction counts. The solver version field is descriptive. Some sites are first projected and later eliminated, so the counts can overlap.

```sh
sha256sum --quiet -c SHA256SUMS
for p in adamantane six_site_strict_100 tetrahelix_72
do
  python3 -IB tools/ring_algebraic_witness.py --input "verification/$p.json" --verify "verification/$p-sat.json"
done
```

## Repeat the independent solver experiment

The mixed report has 44 cases. It includes 27 algebraic witnesses and 17 solver refutations. The verifier checks positive results using integer and rational arithmetic. It repeats negative searches using the same solver and optimizations. A repeated refutation remains solver evidence. This program is independent of Lean and cannot validate the chemical interpretation of its input.

Use a Python environment with z3-solver 5.5.0.0 installed. Versions affect solver choices, so compare the status and validate witnesses instead of comparing coordinate strings. The solver timeout excludes exact replay. An unresolved search has status unknown and exits with code 2.

```sh
python3 -B tools/ring_algebraic_witness.py --self-test
python3 -B tools/ring_algebraic_witness.py --verify verification/observations.json
python3 -B tools/ring_algebraic_witness.py --bits 64 > new-report.json
python3 -B tools/ring_algebraic_witness.py --verify new-report.json
```

The [tool](../../../../tools/ring_algebraic_witness.py) documents the request format. The three single-case requests are complete examples. The 72-site helical graph has sites of degree six. It tests an algorithmic shortcut. No carbon valence assumption applies to that graph. The two six-site constructions in Lean and Python choose different points within the same measured windows.

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalChoiceResults
```

There should be 281 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalChoiceResults
  '
```

The plan (`verification/focused-build.plan` in the ZIP), incremental build (`verification/focused-build.log` in the ZIP) and cached recheck (`verification/recheck.log` in the ZIP) are from the development tree. The temporary index exposed 808 local modules, of which the focused import closure selected 281. All selected sources are here. The 78 UniversalChoice modules contain 386 kernel-authority assertions, including repetitions, and 15 executable guards. Checkout paths were shortened in logs. The proof of the six-site result uses the correctness theorem of the rate compiler. It avoids reducing the full elimination program at that input.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
