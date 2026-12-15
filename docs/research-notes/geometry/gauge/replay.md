# Replay guide · When the error forgets the ring, count the assignments

[Geometry studies](../) · [Download the ZIP](../../packages/universal-gauge.zip) · [Study](README.md) · Run commands from the extracted ZIP.

Open the [offline decoder](universal-gauge.html) in a browser. Read the [research note](README.md), the [ideal coordinate calculation](ideal.md) and the [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalGaugeResults.lean).

There are three distinct levels of evidence. Lean checks the finite choice algorithms, the spatial reduction and the consequences of the stated mask or transfer rules. Exact Python arithmetic establishes the geometric premises for the 72-carbon model and verifies the query limits by finite search. The decimal export experiment tests how sensitive the answers are to rounding. No energy, laboratory observability or naming standard is assumed.

## Reproduce the numerical and finite proofs

Use a fresh extraction. Python 3.10 or later suffices for the following commands. The searches may take a minute or longer. The earlier export depends on platform floating-point math. The ideal calculation uses integer arithmetic only.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -B tools/ring_bottleneck_audit.py --self-test
python3 -B tools/ring_bottleneck_audit.py --verify verification/bottleneck.json
python3 -B tools/ring_bottleneck_audit.py > bottleneck.json
cmp verification/bottleneck.json bottleneck.json
python3 -B tools/ring_ideal_exchange_audit.py > ideal_exchange.json
cmp verification/ideal_exchange.json ideal_exchange.json
python3 -B tools/ring_exchange_spectrum.py > spectrum.json
cmp verification/spectrum.json spectrum.json
python3 -B tools/ring_exchange_precision.py > precision.json
cmp verification/precision.json precision.json
python3 -B tools/ring_exchange_reference_bound.py > reference.json
cmp verification/reference.json reference.json
python3 -B tools/ring_exchange_probes.py > probes.json
cmp verification/probes.json probes.json
```

The [spectrum replay](../../../../tools/ring_exchange_spectrum.py) includes the three-round adaptive obstruction for known references. The [full search](../../../../tools/ring_exchange_reference_bound.py) independently establishes this obstruction and also excludes every fixed four-reference panel. Its optional run needs NumPy and Numba, tested with versions 2.3.5 and 0.64.0. It uses up to eight threads and may take several minutes.

```bash
python3 -B tools/ring_exchange_reference_bound.py --exhaustive > reference-exhaustive.json
cmp verification/reference-exhaustive.json reference-exhaustive.json
```

For a new pair of fixed frames see the input specification in [the exchange solver](../../../../tools/ring_bottleneck_audit.py). For the finite row selection API see [the Lean examples](../../../../TetraStereo/Combinatorics/UniversalGaugeReplay.lean). Earlier audit modules are included as import dependencies. Their unrelated datasets are outside this package.

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalGaugeResults
```

There should be 108 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalGaugeResults
  '
```

The plan (`verification/focused-build.plan` in the ZIP) and log (`verification/focused-build.log` in the ZIP) record the final incremental target. A temporary index exposed 730 local project modules. The focused target selected 108, all present here. Of these, 42 are UniversalGauge modules with 285 kernel-only assertions including repeated checks at the entry point, and 19 executable guards. The incremental check reused prior bounded compilations. Its time is not the time required to build the full dependency closure. Checkout locations in the log were shortened. Relative links back to the earlier standalone research note were removed from the archive copies.

## Distribution notes

This standalone edition uses the study’s original Lean and replay sources. The build guide covers the selected module. Recorded logs abbreviate local paths and host names. The checksums cover the files in this edition. The recorded builds used the research checkout and its cache. A successful replay of a numerical example does not verify a general theorem.
