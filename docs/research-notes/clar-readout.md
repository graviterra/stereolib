# How many phases can a benzenoid hide?

[83-page preprint](https://github.com/graviterra/mathematics/blob/main/preprints/clar-readout/2026-12-18/manuscript.pdf) · [Reproduction files](https://github.com/graviterra/mathematics/tree/main/preprints/clar-readout/2026-12-18) · [Interactive experiments](https://www.graviterra.org/clar-number) · [Stereolib sources](https://github.com/graviterra/stereolib/tree/main/TetraStereo/Combinatorics)

A drawing is a perfect matching. Put an oriented spin singlet on every matched edge. The promised space consists of all complex linear combinations of those products. For mixtures the promise concerns the entire range. The graph is labelled. The common-axis experiment measures every spin along one axis. The X/Z experiment allows an independent choice at each site. Both supply full joint probabilities. A single setting can require many copies.

The 18 December 2026 edition adds a direct proof of the graph step in lattice coordinates, a 38-site test between the two earlier examples, a connected family with exponentially many continuous parameters, one-setting tomography, statistical bounds and refinements on locality. It preserves the [earlier snapshot](https://github.com/graviterra/mathematics/tree/main/preprints/clar-readout/2026-12-17). Both are AI-assisted research preprints.

## What was checked

The package contains the exact local import closure of 16 terminal targets in Lean 4.28.0. We matched all 1,421 sources to successful incremental compilations in bounded workspaces. Each complete target closure was checked against one workspace with matching source and transitive build fingerprints, recorded successful progress and both compiled artifacts. The final bounded runs reused those caches. We did not do a fresh cold build of the combined release. We include no compiled cache.

There are 3,425 explicit `assert_kernel_only` commands in 1,409 files. The checker limits axiom dependencies of named results to `propext`, `Classical.choice` and `Quot.sound`. Other files contain infrastructure, definitions and data. A count of checks is not a count of distinct mathematical discoveries. The paper also gives alternative proofs. The graph interpretation of the formal coordinate hypotheses, the historical assessment and the sharper nonimmersion consequence on 50 sites need separate reading. The supplementary probe count remains an interval. The 38-site real pure target deduction against mixtures is presented as a manuscript consequence. No chemistry experiment, peer review or priority claim is implied.

## Reproduce the finite calculations

Extract the ZIP outside an existing checkout. From its `clar-readout` directory, with Python 3.11 or later and GNU coreutils, run

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B check_clar_readout.py
python3 -B check_clar_successor.py
python3 -B check_pauli.py
```

Compare with `readout-check.txt`, `successor-check.txt` and `pauli-check.txt`. The second script reads the shipped Lean tables to reconstruct and test the certificates. The third computes directly with Gaussian integers on two orientations of chains with one to three faces. It checks 34,944 strings, 20 pair histograms and six ranks. In Stereolib use the same three filenames under `validation/`. These checks do not invoke Lean. The paper can be typeset with `tectonic manuscript.tex`.

## Inspect and replay Lean

The following Bash commands are for the extracted package only. The helper uses Git's tracked-source list. The two Git commands create an index in the extracted project without committing or contacting any remote.

```bash
cd lean
sha256sum --quiet -c checked-targets.sha256
git init -q
git add TetraStereo
targets=()
while IFS= read -r name; do targets+=(--module "$name"); done < roots.txt
python3 -B tools/build_lean_project_bounded.py --check "${targets[@]}" > local-plan.txt
diff -u plan.txt local-plan.txt
```

The plan covers just the selected modules and dependencies. Inspect it first. For one target use, for example, `--module TetraStereo.Combinatorics.UniversalMolClarOuterPanel` with both the plan and build commands. The tab-separated ledger `replay.tsv` gives the source digest and the helper's transitive fingerprint per module. These identify inputs. A fresh run is the way to check the proofs independently.

Install the pinned Lean toolchain and allow access to the pinned Mathlib dependencies. Use an enforced aggregate limit for the helper, Lake, Lean and every descendant. An example for Linux with a working user systemd manager and cgroup v2 follows. It stops if the specified limits are unavailable. A cold run may take substantial time. The helper saves progress.

```bash
systemd-run --user --scope --property=MemoryMax=6G --property=MemorySwapMax=0 \
  bash -ec '
    group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
    test "$(cat "$group/memory.max")" = 6442450944
    test "$(cat "$group/memory.swap.max")" = 0
    exec python3 -B tools/build_lean_project_bounded.py "$@"
  ' bounded-replay "${targets[@]}"
```

Use no umbrella build or executable target. In Stereolib follow its BUILDING.md with the same selected module names.

## A sign convention worth checking

The event files use stored amplitude `A(s) = (-1)^|s_L| v(s_L,1-s_R)` and probes `((1-t)/2,(1+t)/2)`. The introductory comment in Packing uses a right signed swap and the reversed local parameter. Use the physical conversion in the Physical files for sign-labelled outcomes. Stored X positive means physical X negative on the left and positive on the right. Stored Z bit one maps to physical bits one on the left and zero on the right. For the 38-site spectator test, the stored positive pair gives probabilities 9 and 5 in units of 2⁻²³. The physical positive pair gives 1 and 5 in those units. A polynomial contrast of 1/16 is a raw value before normalization. The XYZ setting is specified directly in physical bras, with the negative Y eigenvalue first.



## Clar readout proof map

Use the Lean source root containing `TetraStereo`. Each **file** below is the suffix of `TetraStereo/Combinatorics/UniversalMolClar….lean`. Add `TetraStereo.Clar.` to each **declaration**. For example, `Solid` gives `TetraStereo/Combinatorics/UniversalMolClarSolid.lean` and `Hex.readout` means `TetraStereo.Clar.Hex.readout`. The file suffix and the Lean namespace can differ.

A `Chart` embeds a finite bipartite graph in the honeycomb lattice. `Hex.Solid` imposes the additional filled-region conditions. Write $n$ for the number of perfect matchings and $D$ for the number of distinct doubled edge multisets, retaining multiplicities. State counts identify global phase. A setting gives a whole labelled probability law. A scalar entry is one number from such a law. Unless copies are counted explicitly the data are exact.

[Graph and rays](#graph-pure-rays-and-equality) · [Support](#which-states-are-admitted) · [Common axis](#one-common-axis) · [Fixed settings](#what-a-fixed-measurement-recovers) · [Copies](#copies-and-testing) · [Rank](#rank-and-marginal-order) · [Chains](#chains-of-50-site-patches) · [Physical data](#physical-outcomes-and-doubled-columns) · [Six-site tests](#six-site-recovery-and-fixed-supplements)

## Graph, pure rays and equality

| File | Declaration | What to check |
|---|---|---|
| `Stripes`, `Cuts` | `stripes`, `Expansion.constant_iff` | Two isolating strings per occupied bond. A cut has constant spin count precisely when no active matching crosses it. |
| `Fiber`, `Rays` | `xz_fiber`, `rays`, `ray_count` | At a nonvanishing corner, normalize the multiaffine amplitude. The $X/Z$ fiber has $2^b$ rays for $b$ independent nonreal factors. The list exhausts physical pure rivals and preserves the active drawings. |
| `Law`, `Solid` | `sharp`, `Hex.minimax`, `Hex.packing_iff`, `Hex.readout` | On a chart the exponent is the maximum packing alternating for one matching. On a nonempty solid chart with a matching this equals the Clar number. `Sharp` includes orthogonal attainment. |
| `Decagon` | `Decagon.failure` | A nonsolid ten-cycle has Clar number zero and sharp exponent one. |
| `StripPacking` | `Hex.Strip.packing` | On a solid chart a maximum family of disjoint switches for one matching traces perimeters of disjoint straight strips. |
| `StripPhysical`, `StripState` | `Hex.Strip.physical`, `Hex.Strip.Extremal` | Attaining the maximum pure ambiguity on a solid chart forces straight strips, full recombination of active drawings and coefficient factorization. |
| `AceneChart`, `AceneAll` | `Acene.horizontal`, `Acene.vertical`, `Acene.complete`, `Acene.drawings` | Two orientations of the same linear acene. Its $h+1$ drawings are indexed by the selected rung. |

For the three finite graphs see `Examples` and `Disks` for `Patch28.clar`, `Patch50.clar` and their `disk` witnesses. `Counts` gives `Patch28.drawings` and `Patch50.drawings`. `Patch38` supplies `Patch38.clar`, `Patch38.disk` and `Patch38.drawings`. In site order 28, 38, 50 the matching counts are 34, 136, 680 and the Clar numbers are 4, 5, 7.

## Which states are admitted?

| File | Declaration | What to check |
|---|---|---|
| `SupportAxes`, `SupportBasis` | `Support.singlet_support`, `Support.support_test`, `Support.dimension` | On a finite two-degenerate graph, singlet invariance plus computational support on matching-compatible strings characterizes the matching span. Its dimension counts matchings. |
| `SupportHoneycomb`, `SupportConfinement` | `Support.chart_two`, `Support.drawn_test_x`, `Support.Drawn.confine` | The graph hypothesis holds on every chart. `Support.Drawn` means every ensemble column is in the matching span. The computational support test and zero total $X$ suffice. A total-singlet rival sharing a drawn target's $Z$ law is drawn. |
| `SupportLeakage` | `Support.chart_two_setting` | Bounds squared ensemble error to a drawn approximation. The approximation may be unnormalized. |
| `SpectralGram`, `SpectralFactor` | `Quantum.Spectral.density_mul`, `Quantum.Spectral.read_trace`, `Quantum.Spectral.rank_iff` | The column ensemble $A$ represents $AA^*$. The entrywise `gram` convention transposes this density. Minimum factor width equals ordinary matrix rank. |

`Support.TotalSinglet` requires singlet support column by column. A density commuting with common rotations can also contain higher-spin sectors.

## One common axis

| File | Declaration | What to check |
|---|---|---|
| `Signals`, `Binomial` | `Matching.finite_or_circle`, `Matching.uniform`, `Frame.binomial` | Finiteness of **all** fibers is equivalent to real identification up to sign. Failure produces a circle. Under that identification hypothesis the bound is $\binom{2n-2}{n-1}$. |
| `Generic` | `Matching.generic` | For a solid chart with a matching, a fixed list suffices almost everywhere on the normalized matching sphere, up to phase and conjugation. Full coefficient support also yields a finite list of at most $2^{n-1}$ rays. |
| `ParityLower`, `ParitySharp`, `ParityAdaptive` | `Parity.required`, `Matching.sharp_generic`, `Matching.adaptive_sharp` | On a solid chart the generic optimum is 0 for one drawing, 2 for two, then $2n-1$. Outside one null set every shorter list fails. The adaptive lower bound counts distinct labels visited by a deterministic tree with exact answers and pure matching rivals. |
| `ParityAdaptive`, `Panel38` | `Patch28.adaptivePanel`, `Patch50.adaptivePanel`, `Patch38.adaptivePanel` | Generic costs are 67, 1,359 and 271 respectively. |
| `Columns`, `SupportReal` | `Columns.pure_iff`, `Support.real_singlet`, `Support.real_unrestricted` | Independent binary columns suffice for coincidence of pure matching $Z$ and $X/Z$ fibers. A real pure target then has uniqueness against singlet mixtures. Adding common $X$ allows arbitrary rivals. |
| `EarLaw` | `Ear.pruning` | Adding a five-edge path across a retained edge preserves and reflects column independence, coincidence of the pure fibers and finiteness of every fiber. |
| `Minor`, `Benzo` | `Patch28.full_rank`, `Patch28.column_count`, `Patch28.one_axis` | All 398 doubled columns are independent. The maximum pure fiber is 16. |
| `Four38`, `Bounds38` | `Patch38.classify`, `Patch38.one_axis`, `Patch38.intermediate` | When the two pure fibers differ on 38 sites, the one-axis fiber is precisely two conjugate pairs. All fibers are finite and the maximum is 32. |
| `LoopStates`, `TorusOriginal` | `Circle.normalization`, `Circle.same_z`, `Torus.exact_circle`, `Torus.originalDisk` | On 50 sites the displayed phase family exhausts the original pure singlet fiber. The mixed singlet fiber is a disk. |
| `LoopStarCriterion`, `LoopStarProfile`, `LoopStar` | `Star.law_constant`, `Star.Coincident.profile`, `Circle.per_sector` | For the coincident-support construction with distinct second and third drawings, unit phases first reveal their imaginary coordinate at order three and both at four. The specified patch has $15\cdot2^{92}$ responsive Pauli words per parity. |

## What a fixed measurement recovers

Both states below are matching mixtures of known trace one unless the row allows arbitrary competitors. Real product data are expectations of products of real symmetric one-spin probes. These are equivalent to all $X/Z$ tables. They can agree on distinct complex densities.

| File | Declaration | What to check |
|---|---|---|
| `StripeRank`, `TwinCriterion` | `Stripe.hierarchy`, `Twin.criterion` | Common-axis data determine every real product statistic on mixtures exactly when the binary doubled columns are independent. Pure-state coincidence implies finite fibers. |
| `StripeMinimum`, `PhysicalPanel` | `Stripe.minimum`, `Physical.attains`, `Physical.marginal_lower` | The triangular construction reaches $D-1$ entries. Even arbitrary labelled $X/Z$ marginal probabilities require this many. |
| `TwinIndependent`, `TwinTable`, `TwinReadout` | `Twin.full`, `Twin.one_setting`, `Twin.minimum` | Right sites use $Z$. Left sites use $X$ on odd rows and $Z$ on even rows. One setting recovers all real product data. The optimum for fixed real-linear readings is $D-1$. |
| `XYZIndependent`, `XYZTomography`, `XYZPauli` | `XYZ.full`, `XYZ.tomography`, `XYZ.sharp` | The three-colour Pauli pattern separates all $n^2$ ordered columns on any chart. A single full table recovers the complex density in the span. |
| `XYZMinimum`, `FourMinimum` | `XYZ.minimum`, `Four.lower`, `Four.adaptive` | A choice of $n^2-1$ pattern entries attains the scalar lower bound. The adaptive bound uses a worst-case normalized input with a nonempty drawing set. |
| `PlaneSharp`, `TrioExamples` | `Plane.two_axes`, `Trio.disk28`, `Trio.disk38`, `Trio.disk50` | For $n\ge2$ even all settings using at most two axes per copy miss one fixed pair. Three-axis scalar optima on 28, 38 and 50 sites are 1,155, 18,495 and 462,399. |
| `MirrorThree` | `Mirror.three`, `Mirror.sharp` | Against arbitrary physical rivals the common $Z$, common $X$ and patterned bases suffice. Three fixed product bases are necessary for $n\ge2$. |
| `OuterPanel`, `OuterLower` | `Outer.minimum`, `Outer.lower`, `Outer.adaptive` | On nonempty sites with a matching the ambient optimum is $n^2$ real-linear readings. One scalar combines both leakage tests. |

## Copies and testing

| File | Declaration | What to check |
|---|---|---|
| `XYZIsolation`, `XYZDecoder` | `XYZ.column`, `XYZ.decoder` | A full-table inverse bound weighted by pair affinity and a bounded unbiased decoder for each coefficient. |
| `SamplingExperiment`, `SamplingCopies` | `Sampling.bounded`, `Sampling.Unbiased.copies`, `Sampling.finite_samples` | For $N>0$ independent outcomes from a normalized matching state and $\varepsilon>0$, failure probability is at most $n^4 8^L/(N\varepsilon^2)$, hence at most $128^L/(N\varepsilon^2)$. $L$ counts varying north edges. This controls all observables with matching matrix elements bounded by one. Estimates may be nonphysical. |
| `XYZHistogram`, `XYZTesting` | `XYZ.six`, `XYZ.exact_error` | Six weighted classes, possibly empty. Equal-prior testing of $(P\pm iQ)/\sqrt2$ for distinct drawings in this fixed basis has error $(1-2^{-1-d/2})^N/2$, with $d$ the north-edge symmetric difference size. These alternatives may overlap. |
| `HiddenFeedbackFrontier` | `Hidden.adaptive_pauli`, `Hidden.adaptive_pauli_clar` | A cover with $a>0$ marked sextets supplies a single orthogonal sign pair for the following tests. |
| `HiddenCyclicFrontier`, `HiddenBatchLower`, `HiddenRouteHierarchy`, `HiddenTripleRounds` | `Hidden.Laboratory`, `Hidden.TwoRound`, `Hidden.Hierarchy`, `Hidden.Rounds` | On fresh copies, two rounds with finite one-spin effects and three rounds with real effects have exponential lower bounds. Three projective rounds achieve success above $3/4$ on one copy. Four real projective rounds succeed perfectly. |
| `HiddenRatesExact`, `HiddenStoredFrontier` | `Hidden.rate_chernoff`, `Hidden.AdaptivePauli.stored_bounds`, `Hidden.AdaptivePauli.stored_advantage` | For this pair at success $2/3$, either Pauli alphabet has sharp copy scale $\sqrt{a+1}\lambda^{-a}$ with its own Chernoff coefficient. Interleaving within a finite pool is allowed. First use charges a copy. Bounds cover the cap and both conditional expected counts. |

## Rank and marginal order

Use $L(r)=1+\lfloor\log_2 r\rfloor$ for positive rank bounds. The second budget $s$ bounds the rank of the entrywise real part in the original real basis. Order counts every retained spin, including sites of fixed dimers.

| File | Declaration | What to check |
|---|---|---|
| `SpectralInertia`, `SpectralParity`, `SpectralAttainment` | `Quantum.Spectral.inertia_min`, `Quantum.Spectral.budget_below`, `Quantum.Spectral.sharp_support` | If a nonzero Hermitian difference uses at least $d\ge1$ imaginary letters per term, each inertia index is at least $2^{d-1}$. For odd $d$ each positive part in any positive decomposition needs real-part rank at least $2^d$. |
| `SpectralQudits` | `Quantum.Spectral.two_budget_levels`, `Quantum.Spectral.two_budget_prices` | Finite local dimensions at least two. Each selected skew support supplies **every** product on it. Exactly the supports through size $w=\min(k,L(r),2\lfloor L(s)/2\rfloor)$ are indispensable. |
| `SpectralCover`, `SpectralMarginals` | `Quantum.Spectral.encoder_gram`, `Quantum.Spectral.marginal_density`, `Quantum.Spectral.no_leakage` | A fixed cover with $k$ labelled hexagons and any fixed dimers. The raw encoder has Gram $8^k I$. Marginal arrays repeat omitted labels. Equality through order two forces a positive rival into the code. |
| `Spectral` | `Quantum.Spectral.two_budget_order`, `Quantum.Spectral.complex_order`, `Quantum.Spectral.real_density_order` | For $k\ge1$ only the target needs cover support. Sharp order against arbitrary physical states is $2k+w$. Use $s=2r$ for ordinary rank and $s=r$ for real targets. |
| `AxisCount`, `AxisSharp` | `Quantum.axis_count`, `Quantum.family_exhausts`, `Quantum.family_two` | In the separate one-axis experiment a pure cover target has a power-of-two fiber among pure singlets. The displayed family attains $2^k$ and agrees through order two. |

## Chains of 50-site patches

| File | Declaration | What to check |
|---|---|---|
| `TorusFamily`, `TorusMixed` | `Torus.family`, `Torus.mixed_fiber`, `Torus.two_setting_fiber` | For $h\ge1$ the connected solid graph has $50h$ sites and Clar number $7h$. For targets in its tensor product of two-dimensional patch spaces, common $Z$ fixes the logical diagonal and confines singlet rivals. Common $X$ and $Z$ confine unrestricted rivals. |
| `TorusUniversal` | `Torus.universal` | For each $1\le q\le2^h$ there exists a table with pure singlet fiber a $(q-1)$-torus, $2^{q-1}$ real rays and at most $q$ mutually orthogonal solutions, attained. Its mixed fiber realizes the complex correlation matrices of size $q$, with extreme ranks exactly $r\ge1$ satisfying $r^2\le q$. |
| `TorCostFour`, `TorCostAmbient` | `TorCost.Locality.confinement`, `TorCost.ambient_joint_ranks`, `TorCost.ambient_real_products` | On code targets four-site $Z$ tests plus $XX$ pairs force unrestricted rivals into the code. Full Pauli recovery needs $2h$ flips and $3h+\min(h,L(r),A_h(s))$ spins, where $A_h$ rounds $L(s)$ down to parity $h$. For all real product data using $X/Z$ the two thresholds are $2h$ and $4h$. |
| `TorCost` | `TorCost.ambient_pure`, `TorCost.ambient_real_pure`, `TorCost.single_patch` | With all Pauli axes the complex and real pure marginal orders are $3h+1$ and $3h+(h\bmod 2)$ for $h\ge1$. Four spins suffice for all mixtures on the single-patch code. |

## Physical outcomes and doubled columns

| File | Declaration | What to check |
|---|---|---|
| `PhysicalPortrait`, `PhysicalRepresentation` | `Physical.event`, `Physical.partial_read`, `Physical.range_iff` | Stored events, actual product effects and all marginal events. The range statement connects the polynomial model to matching ensembles. |
| `Menu38`, `Flows50`, `Menu50` | `Patch38.count`, `Patch50.double_bound`, `Patch50.count`, `Patch50.z_rank` | There are 4,839 and 90,086 doubled columns. On 50 sites the computational rank is 90,047. The integer-flow upper bound and the rank calculation have separate proofs. |
| `PhysicalWitness38`, `PhysicalStar38` | `Physical.signed38`, `Physical.conversion38`, `Physical.pulse38` | Normalized two-$X$ probabilities, the stored-to-physical conversion and the four-spin parity for the 38-site witness. |
| `PhysicalFixed38`, `PhysicalFixed50` | `Physical.fixed_complete38`, `Physical.fixed_complete50`, `Physical.fixed_scale38`, `Physical.fixed_scale50` | A single setting with $X$ on $R_0,R_2$ or $R_{12},R_{19}$ respectively and $Z$ elsewhere supplies $D-1$ absolute probabilities. The common unknown scale results use $D$ entries. |
| `PhysicalDichotomy`, `PhysicalMultipartite`, `PhysicalOrder` | `Physical.collision.dichotomy`, `Physical.collision.multipartite`, `Physical.after_iff` | For the pair constructed from coinciding binary columns the two-$X$ variation is zero or the singlet overlap. When that collision spans the column kernel, order four after $Z$ is sharp for recovering all $X/Z$ tables. |
| `PhysicalFamilies`, `PhysicalBridge` | `Physical.Probe.family_iff`, `Physical.pair_counts` | Given full $Z$, exactly 526 of 703 pairs on 38 sites and 56 of 1,225 on 50 sites suffice for $X/Z$ recovery on mixtures. Conditional two-spin tomography given the spectator bits has the same family criterion. |
| `PhysicalMenus50`, `PhysicalAudit50`, `PhysicalFanRate50` | `Physical.Tile.menus`, `Physical.Tile.audit_minimum`, `Physical.Tile.Fan.six` | On 50 sites each successful pair supplies 39 extra entries. Seven comparisons certify all failures and are necessary. Six is the largest common-center family of settings that individually fail even given $Z$ yet jointly suffice in any pair without a separate $Z$ baseline. |

## Six-site recovery and fixed supplements

The following patch results concern 50 sites. Separate the information already given from the additional tests that each optimum counts.

| File | Declaration | What to check |
|---|---|---|
| `SixSharp`, `SixProfile`, `SixAdaptive` | `Patch50.six_sharp`, `Patch50.scalar_profile`, `Patch50.Baseline.adaptive_profile` | Given $Z$, matching mixtures require order six for real product data. With all marginals through order $t$ also given, the exact extra scalar costs are 39 for $t\le3$, 6 for $t=4,5$ and 0 thereafter. See `SixSchedule` for the separate fixed-pair baselines. |
| `SixPureCount`, `SixPureFiber` | `Patch50.Rigidity.infinite_iff`, `Patch50.Rigidity.fiber` | For a pure matching target the pure singlet $Z$ fiber is infinite exactly on the exceptional plane with both coordinates nonzero. On that plane the mixed singlet fiber fixes the two coefficient masses. |
| `SixPureSharp`, `SixPureOne` | `Patch50.Rigidity.four_sharp`, `Patch50.Rigidity.pure_axes` | For real pure matching targets, order four after $Z$ is sharp against total-singlet mixtures. Common $X$ and $Z$ plus one specified moment give uniqueness against arbitrary mixtures. |
| `SixSelectPrice`, `SixSelectClassification` | `Patch50.Rigidity.optimum`, `Patch50.Rigidity.worst` | For an admissible pure target's given $Z$ table and pure singlet rivals, a plan may depend on the table. Worst costs are one extra scalar for real product data and two for the full ray. |
| `SixCurvePrice`, `SixBethePatch`, `SixRankPatch` | `Six.Curve.Adequate`, `Six.Bethe.patch_line`, `Six.Rank.patch_range` | Given **all real product data**, use predetermined product probabilities for a pure matching target against any pure rival. A particular shifted line requires exactly 1,357 entries. The unrestricted fixed minimum lies between **1,190 and 1,353**. |
| `SixSelectFanHopf`, `SixSelectMenuPatch` | `Six.Fan.hopf_stiefel`, `Six.Menu.patch_product_lower` | The parity obstruction gives the unconditional lower bound. |
| `SixMasterRankOne`, `SixDoubleMoment` | `Six.Master.rank_one`, `Six.Double.sixteen` | Separate complex phase retrieval constructions. There are $4d-6$ rank-one readings when the binary weight of $d-1$ is at least three, and a 57-reading construction at dimension 16. |

**Conditional statements.** `SixRankPatch` gives `Six.Rank.patch_conditional` with lower bound 1,341 only under the explicit nonexistence of a nonsingular real bilinear map with input dimensions 680, 680 and output dimension 1,341. `SixMasterExternal` defines `Six.Master.WangXu` and `Six.Master.Spinor` as propositions. The converse in `SixMasterClassification` at `Six.Master.conditional_criterion` takes both as hypotheses.
