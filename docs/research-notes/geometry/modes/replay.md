# Replay guide · Can every triangle agree while chirality changes?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-modes.zip) · [Study](README.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalModeResults.lean)

Extract the ZIP into an empty directory and run the commands there. The archived paths refer to that directory. Recorded builds used the research checkout and its cache.

TetraStereo · Reproduction snapshot · 15 December 2026

[All-atom results and proof](ring-triangles.md) · [Arbitrary graphs with cyclic distance averages](README.md) · [Lean entry point](../../../../TetraStereo/Combinatorics/UniversalModeResults.lean)

The unlabelled replay compares a fixed family of 4,096 ideal C₇₂H₁₄₄ geometries. It finds 122 classes allowing reflections, 192 using proper rigid motions, and 118 different triangle histograms. The four-site lookup (`verification/mode-paths.json` in the ZIP) and signed coefficients (`verification/mode-handed.json` in the ZIP) recover the proper classes on this family. Distances alone cannot encode the handedness of a mirror pair. Coordinate decoding (`verification/mode-pose.json` in the ZIP) and distance decoding (`verification/mode-unlabelled.json` in the ZIP) have separate noise models. No stability, IUPAC priority, experimental or publication claim is made.

The separate geometric theorem allows arbitrary incidence graphs measured by cyclic mean squared distances. The general results are Lean proofs. The word inventory and exact algebraic coordinates are arithmetic replays in Python.

## Check the computations

Use Python 3.10 or later and a shell in the extracted directory. The saved computations require only the standard library. We ran the 25 tests under Python 3.14.4 and 3.11.15. The reference JSON was generated under Python 3.14.4. Reports containing floating approximations may differ in their last digits across platforms.

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B -m unittest validation.test_ring_mode_audit validation.test_ring_triangle_audit \
    validation.test_ring_unlabelled_audit validation.test_ring_path_count_audit \
    validation.test_ring_handed_audit validation.test_ring_pose_audit
python3 -B tools/ring_mode_audit.py > mode-default.json
python3 -B tools/ring_mode_audit.py --lags 0 4 3 1 3 4 --lags 0 399/100 3 1 3 399/100 --lags 0 401/100 3 1 3 401/100 --chair-report verification/noise-controls.json > mode-controls.json
python3 -B tools/ring_triangle_audit.py --enumerate > mode-triangle.json
python3 -B tools/ring_unlabelled_audit.py > mode-unlabelled.json
python3 -B tools/ring_path_count_audit.py --sweep > mode-paths.json
python3 -B tools/ring_handed_audit.py > mode-handed.json
python3 -B tools/ring_pose_audit.py > mode-pose.json
for item in default controls triangle unlabelled paths handed pose
do
    cmp "mode-$item.json" "verification/mode-$item.json"
done
~~~

For a direct check of all four ambiguous pairs, generate the shapes separately and compare all 1,656,360 triangles on each. The columns in the saved output (`verification/mode-exhaustive.txt` in the ZIP) give the two words, distinct lengths, distinct triangles and whether each word is chiral.

~~~sh
python3 -B - <<'PY'
from collections import Counter
from tools import ring_triangle_audit as t
from tools import ring_handed_audit as h
for left, right in ((83,139), (107,151), (179,295), (283,313)):
    a, b = (t.table(t.ring.ideal(w)) for w in (left, right))
    assert Counter(a.values()) == Counter(b.values())
    keys = {d:i for i,d in enumerate(dict.fromkeys(a.values()))}
    x, y = (t.unordered_triangles(z,keys) for z in (a,b))
    assert x == y and sum(x.values()) == 1656360
    print(left,right,len(keys),len(x),h.is_chiral(left),h.is_chiral(right))
PY
~~~

To regenerate the optional four controls (`verification/noise-controls.json` in the ZIP), the saved run used RDKit 2025.09.6 on Python 3.11.15.

~~~sh
python3 -B tools/ring_chair_audit.py --rdkit --q 8/3 > controls.json
python3 -B tools/ring_mode_audit.py --chair-report controls.json
~~~

## Inspect the proof plan

Use a new, empty directory for extraction, outside an existing checkout. The focused build helper gets its source list from the local Git index. In the extracted directory run

```sh
git init --quiet
git add --intent-to-add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalModeResults
```

There should be 154 selected project modules. The project is a focused extract. The included Lakefile is the original, and the unrelated targets it mentions are outside this archive. The original invocation used the same selected modules within a larger working tree.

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
      --module TetraStereo.Combinatorics.UniversalModeResults
  '
```

The focused plan (`verification/focused-build.plan` in the ZIP), incremental build (`verification/focused-build.log` in the ZIP) and cached recheck (`verification/recheck.log` in the ZIP) come from the working tree with checkout paths shortened. A temporary index exposed 994 project modules. The independent plan (`verification/full-inventory.plan` in the ZIP) using 6,034 modules selected exactly the same 154 sources. The 32 UniversalMode modules contain 182 kernel-authority checks including repeats and 20 executable guards. The extracted replay checks the plan, tests and saved outputs. We used the existing Lean cache for the focused build.
