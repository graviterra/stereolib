# Stereolib

**How much of a molecule’s shape survives when we write it down?** Stereolib studies what stereochemical labels tell us, what they leave out and how to recover missing distinctions. Explore the evidence through molecular structures, reproducible calculations and Lean 4 proofs.

[**Cite Stereolib**](#citation-and-license) · [Citation metadata](CITATION.cff) · [Apache 2.0](LICENSE)

[**Research notes**](docs/research-notes/) · [Literature review](docs/research-notes/novelty/) · [Research packages](docs/research-notes/packages/) · [Try an example](#try-it-yourself) · [Proof status](#status) · [Evaluator guide](docs/ring-evaluator.md) · [Full results](RING_STATUS.md)

[**Explore a ring**](https://www.graviterra.org/stereolib) · [**Compare structures**](https://www.graviterra.org/stereolib-compare) · [**Browse the research library**](docs/research-notes/)

## Permutation cycles and ground-state symmetry at a return in total spin

Two eight-site rings have the same sequence of ground spins. Only one returns with opposite reflection parity. The difference is decided while a triplet lies below both singlets. Weighted counts of permutation cycles recover the symmetry of the full ground space.

[**Paper · 16 pages**](docs/research-notes/spin-return.pdf) · [Explore the rings](https://www.graviterra.org/spin-return) · [Proof guide](docs/research-notes/spin-return.md) · [Spin precedents](https://github.com/graviterra/mathematics/tree/main/preprints/spin-return/2026-12-18/docs/papers/spin-symmetry-return/loop-precedent.md) · [Mathematical precedents](https://github.com/graviterra/mathematics/tree/main/preprints/spin-return/2026-12-18/docs/papers/spin-symmetry-return/math-precedent.md) · [Reproduction ZIP](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/spin-return/2026-12-18/reproduction.zip)

## When the singlet returns in a six-spin magnet

A singlet gives way to a triplet and then a different singlet. We find the exact exchange window for this return, count five independent ground states at its peak and locate a later change that leaves the spin unchanged.

[**Paper · 15 pages**](docs/research-notes/v6-reentry.pdf) · [Explore the diagram](https://www.graviterra.org/v6-reentry) · [Proof guide](docs/research-notes/v6-reentry.md) · [Reentry precedents](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/reentry-precedent.md) · [Five-state precedents](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/multiplicity-precedent.md) · [Reproduction package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-reentry/2026-12-18/reproduction.zip)

## One Pauli pattern reveals what two axes hide

On 50 sites, **128 mutually orthogonal states** can agree on every X/Z experiment. For any finite honeycomb graph with a perfect matching, one fixed X/Y/Z pattern determines every density in the span of the matching singlets. Explore the three solid patches and see how the odds of guessing a hidden sign change with the number of copies.

[**Expanded paper · 83 pages**](docs/research-notes/clar-readout.pdf) · [Experiment](https://www.graviterra.org/clar-number) · [Proof guide](docs/research-notes/clar-readout.md) · [Lean theorem](TetraStereo/Combinatorics/UniversalMolClarXYZPauli.lean) · [Exact checks](validation/check_clar_successor.py) · [Source package](https://github.com/graviterra/mathematics/tree/main/preprints/clar-readout/2026-12-18)

## Four loops and the energy variance of a six-spin singlet

Four different rings describe one singlet. When the twelve exchange strengths vary, **the energy variance equals the squared distance to the nearest choice that keeps this state an eigenstate**. The four alternating sums around the rings give both quantities directly.

[**Paper · 13 pages**](docs/research-notes/v6-variance.pdf) · [Interactive experiment](https://www.graviterra.org/v6-variance) · [Proof guide](docs/research-notes/v6-variance.md) · [Historical precedent](https://github.com/graviterra/mathematics/tree/main/preprints/v6-variance/2026-12-17/precedent.md) · [Reproduction package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-variance/2026-12-17/reproduction.zip)

## What is real about resonance?

Two lists of spin pairings on benzene give the same state, amplitude for amplitude. The six pairings have exactly one independent relation. Restrict the pairs to ring edges and the ambiguity disappears. A separate proof shows why even the pattern of zero amplitudes identifies the active ring-edge pairings of benzo[a]coronene in this model.

[**Illustrated note**](docs/research-notes/resonance.pdf) · [Benzene proof](TetraStereo/Combinatorics/UniversalMolResonanceBenzeneKernel.lean) · [Fused-ring proof](TetraStereo/Combinatorics/UniversalMolResonanceIsolateBenzo.lean) · [Research package](https://github.com/graviterra/mathematics/tree/main/preprints/resonance/2026-12-17/)

## Can one number identify a ring?

Take four unit rods joined in a loop. Two readings at +1 and −1 recover its shape up to proper motion and the eight ring symmetries. Each reading alone loses information. With one continuous invariant reading, a gain limit of one and error of ±1.5, every optimum must ignore the shorter diagonal. The loss measures ambiguity in sorted squared diagonals.

[**One base for every ring**](docs/research-notes/one-base-for-every-ring.pdf) · [**What an optimal reading must forget**](docs/research-notes/what-an-optimal-reading-must-forget.pdf) · [Lean proofs and sources](https://github.com/graviterra/mathematics/tree/main/preprints/ring-readings/2026-12-16/)

## Can four marks describe a whole spatial ring?

[**One direction and four marks determine a spatial ring**](docs/research-notes/four-marks.pdf) · [Try a flip](https://www.graviterra.org/discoveries#four-marks) · [Proofs and data](https://github.com/graviterra/mathematics/tree/main/preprints/four-marks/2026-12-16) · [Lean theorem](TetraStereo/Combinatorics/UniversalMolFluxDepthRingPhysical.lean)

A drawing and 22 edge lengths admit **705,432** closed lifts. Only **2,730** avoid all unintended intersections. Each surviving lift is determined by one direction and four marked positions. Change one vertex at a time and the marks slide along a path. The two components each contain **1,365** lifts, with a maximum shortest distance of **44** flips.

The drawing fixes every projected site. The result counts labelled polygons with zero-thickness edges. It makes no prediction about stable chemical conformations.

## Can two paths close from the same starting state?

**[Read the research manuscript · PDF, 15 pages](docs/research-notes/universal-reconstruction.pdf)** · [Proof and source files](https://github.com/graviterra/mathematics/tree/main/preprints/reversible-reconstruction/2026-12-16/) · [More manuscripts](docs/research-notes/)

Two seven-state networks give the same return count for every individual walk. Require two walks to return from the **same start** and the counts become one and zero. The example leads to a general reconstruction theorem. For up to 8,597 states, testing all permitted combinations of at most five walks identifies a system of named reversible moves up to relabeling. Moves may be blocked.

[See the seven-state example](TetraStereo/Combinatorics/UniversalMolPortSharp.lean) · [Read the degree-three ring theorem](TetraStereo/Combinatorics/UniversalMolPortDoubling.lean) · [Try the executable comparison](TetraStereo/Combinatorics/UniversalMolPortExample.lean)

The ring construction counts assignments in a specified discrete model. Establishing that those assignments represent the possible shapes of a particular molecule requires separate geometric evidence.

## How many sites determine a ring?

Move one mark on an eleven-site ring. Every four-site parity count stays the same. One six-site reading gives **52 versus 68**. Under this measurement rule, the exact order varies even among prime lengths. Lean verifies orders **2, 4 and 6** for lengths **3, 7 and 11**.

[![Two eleven-site rings agree at order four, then separate at order six.](https://raw.githubusercontent.com/graviterra/mathematics/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/eleven.svg)](https://github.com/graviterra/mathematics/tree/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/four-site-recovery/ELEVEN.md)

The first separating order for any two inequivalent rings is the multiplicity of one polynomial root. The proof covers binary patterns with no chosen origin, generator or color orientation. Physical molecules may distinguish more than this model observes.

**[When decay turns into growth](https://github.com/graviterra/mathematics/tree/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction)** If more than a quarter of the nonzero changes of step preserve a prime ring around one center, its six-site parity table identifies it. The [Lean proof](TetraStereo/Combinatorics/FourLawXResults.lean) also constrains possible counterexamples. A [29-site example](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction/TURN.md) reaches its minimum after one step. [490-module archive](https://raw.githubusercontent.com/graviterra/mathematics/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction/reproduction.zip)

**[When can a six-site measurement recover a binary ring?](https://github.com/graviterra/mathematics/tree/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/return)** A [decoder](TetraStereo/Combinatorics/FourLawUExecute.lean#L24) reconstructs a presentation from the parity table whenever a quadratic test succeeds in either color. An independent test on the source word can decrease at first. Lean proves that [once it rises, it keeps rising](TetraStereo/Combinatorics/FourLawWConvex.lean#L45). Whether every prime-length word triggers a rise remains open. [471-module proof package](https://raw.githubusercontent.com/graviterra/mathematics/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/return/reproduction.zip)

**[Six sites per reading recover every binary ring at a safe prime](https://github.com/graviterra/mathematics/tree/943bbcec5e03b5db2ca249381cd0ae8fa5c0d73e/preprints/ring-order/2026-12-16/selector)**. A safe prime p has (p − 1)/2 prime too. For p ≥ 7, exactly [6p + 2 labeled words](TetraStereo/Combinatorics/FourLawQCensus.lean#L27) fail to isolate opposite steps from pair correlations. Each such word has a [centered symmetry](TetraStereo/Combinatorics/FourLawQDilation.lean#L51) that makes the selector unnecessary. The two eleven-site words above prove that [six is sharp across this family](TetraStereo/Combinatorics/FourLawQConstant.lean#L62). [392-module proof archive](https://raw.githubusercontent.com/graviterra/mathematics/943bbcec5e03b5db2ca249381cd0ae8fa5c0d73e/preprints/ring-order/2026-12-16/selector/reproduction.zip)

At length 31, [twelve sites suffice for all words and six for the certified example](TetraStereo/Combinatorics/FourLawQResults.lean#L16). For unrestricted primes, the best uniform constant remains between six and eighteen. [Earlier eight-site argument](https://github.com/graviterra/mathematics/tree/bccb177e9323c94d4cf2b0b492e9aa20aded8d9e/preprints/ring-order/2026-12-16/prime) · [Exact remaining criterion](TetraStereo/Combinatorics/FourLawQBoundary.lean#L20)

**When does a fixed number of sites per reading suffice?** Exactly when the lengths under study have a bounded number of distinct prime divisors. Lean now proves [the unrestricted upper bound](TetraStereo/Combinatorics/FourLawFUpper.lean#L15) and [the family criterion](TetraStereo/Combinatorics/FourLawFUpper.lean#L25). [Fourier argument](https://github.com/graviterra/mathematics/tree/f98774935d330d642ccd2d49e7cdc3f50d536113/preprints/ring-order/2026-12-16/fourier) · [Reproduce all 314 modules](https://raw.githubusercontent.com/graviterra/mathematics/f98774935d330d642ccd2d49e7cdc3f50d536113/preprints/ring-order/2026-12-16/fourier/reproduction.zip)

[**Read the paper**](https://github.com/graviterra/mathematics/blob/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/ring-order-law.pdf) · [Lean proof](TetraStereo/Combinatorics/FourLawPolynomial.lean#L69) · [Check the parity counts](TetraStereo/Combinatorics/FourSix.lean) · [Download the proof package](https://raw.githubusercontent.com/graviterra/mathematics/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/reproduction.zip) · [All three studies](https://github.com/graviterra/mathematics/tree/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/)

## Can a ring reveal a pattern it has lost?

A binary pattern repeats every 2, 3, 5 or 7 sites. Change up to 29 signs on a 210-site ring. Even if the pattern stops repeating, **three exact counts recover its original period**. Lean proves that ticks 1, 5 and 119 suffice. A separate finite check rules out every fixed pair.

[**See the two damaged rings**](https://www.graviterra.org/findings#memory) · [Read the proof](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-witnesses/2026-12-16/) · [Why 1,470 sites are different](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/four-counts/) · [15 studies on ring measurements](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/)

**[One chain can represent every joint rate pattern](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/moving-rates/)** in the stated polynomial model. With *n* measurements, a chain of *n* + 1 hinged rings starts flat. Two additional measurements encode the source problem. This transfer preserves attainable rates. Molecular stability and physical realization require separate evidence.

## Can every rational test pass while a ring fails to close?

Vary one bond length in an eight-site cube while holding a prescribed bend fixed. A four-membered ring flattens at one irrational length and reverses its pucker. The local handedness at both junctions stays fixed. A strict angle test excludes exactly that flat state. **Every rational length in the interval passes.** Comparing the endpoints with the exact critical length detects the gap.

Allow the length and bend parameter to vary together. In two specified measurement windows, the first exact decimal pairs on the transition require **340 and 1,494 decimal places**. These are properties of an exact geometric model. They do not predict experimental precision or molecular stability.

[**See the cube**](docs/research-notes/geometry/guard/guard-bridge.md) · [Why the number base matters](docs/research-notes/geometry/guard/guard-precision.md) · [Which finite tests suffice?](docs/research-notes/geometry/guard/) · [Lean statements](TetraStereo/Combinatorics/UniversalGuardResults.lean)

## Can every triangle agree while chirality differs?

Two ideal 216-atom rings have the same 23,220 distances and the same 1,656,360 triangle shapes when collected without shared atom labels. One has a mirror plane. The other is chiral. Keeping track of **which triangles share atoms** changes what we can infer.

[**Compare the two rings**](docs/research-notes/geometry/modes/ring-triangles.md) · [Inspect the exact calculation](tools/ring_triangle_audit.py) · [Explore all eighteen geometry studies](docs/research-notes/geometry/)

## What would a conversion test miss?

A conversion test passed all 40 fully specified configurations of a model cage. When the test included partially specified records, 36 of the 621 observations came back allowing twice as many configurations. Comparing the sets of allowed configurations catches a loss that a test suite of fully specified structures would miss.

[**Six findings for chemists and mathematicians**](docs/research-notes/#six-tests-for-molecular-data) · [Inspect the cage example](https://www.graviterra.org/stereolib-compare) · [Replay the conversion](validation/ring-chronology/check_partial_cage_exchange.py)

## Can a cage have a hand when every ring is unknotted?

[**Read the 16-page research draft**](docs/manuscript/original/manuscript.pdf) · [Integrated manuscript](docs/manuscript/integrated/manuscript.pdf) · [Source, data and verification packages](docs/manuscript/)

The six-site example opens a study of when two drawings can move into one another while bonds stay straight. Both project drafts are available for scientific review. The [evidence guide](docs/manuscript/#verification-packages) connects each version to its calculations, coordinates and proof records.

## When every answer ties, count the ways to get it

Imagine a library of **2,048 shapes of the same ideal ring**. Compare an unknown shape with a reference by matching the hydrogens as closely as possible. Every wrong reference gives exactly the same best error. How could you identify the shape?

**Count the matches that tie for best.** For distinct classes, comparing squared distances through eight bonds gives 97 different counts. Choose each reference using the previous answers and **four comparisons always suffice**. Three can leave two possibilities. The model uses exact coordinates on a 72-carbon ring and identifies reflections. Rounding can destroy the ties.

[**Try the decoder**](https://www.graviterra.org/stereolib#sl-counts) · [Read the proof and limits](docs/research-notes/geometry/gauge/) · [Explore eighteen geometry studies](docs/research-notes/geometry/)

**Why three dimensions matter.** In [a six-site example](docs/research-notes/geometry/choice/), twelve squared distances force another to equal 2. Allow a fourth dimension and every positive value up to 4 fits the same data. Back in three dimensions, any error multiplier greater than 11 works for sufficiently small errors in those squares. Exactly 11 fails, however small the tolerance.

## Any four turns fit. All five force a collision.

Take a strip of six-membered rings with 21 carbon atoms. Fix the orientation at five places along one side. **Two different carbons now have to occupy the same point.** Release any one of those five choices and the whole strip fits in three dimensions. Try all five ways to repair it.

[**Try the 21-carbon strip**](https://www.graviterra.org/stereolib#sl-turns) · [Read the proof](docs/research-notes/cages-note.pdf) · [Inspect 23 Lean conclusions](TetraStereo/Combinatorics/HexagonResults.lean) · [Download the examples](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-theorems.zip)

**How far apart must the atoms stay?** In this model all carbon bonds have equal length and the angles are exactly tetrahedral. If nonbonded carbons may come as close as one bond length, no fixed number of turns per test works for every strip length. Require even slightly more space, up to the [geometric limit](RING_STATUS.md#when-five-turns-cannot-coexist), and **pair tests suffice**. Just eight orientation patterns remain at each length.

| Try another experiment | What to look for |
| --- | --- |
| [Bring three bridges together](https://www.graviterra.org/stereolib#sl-bridges) | Each pair closes on its own. The cap separations they require are **0.00, 5.12 and 5.20 Å**. Can all three share one structure? [Projection and coordinates](docs/research-notes/overlap-note.pdf) |
| [Swap two endpoints](https://www.graviterra.org/stereolib#sl-swap) | The decoder keeps selecting the same vertex for each input. One swap halves or doubles the number of lattice classes. [Proof and replay](docs/research-notes/one-decoder.pdf) |

[**Explore 277 mathematical results, examples and open questions**](docs/research-notes/mathematics.md) · [Which finite groups occur in dimension nine?](docs/research-notes/sixth-note.pdf)

**[Zero sums in five dimensions](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/zakharov/threshold-2026-12-16/)** · The [empty simplex argument](docs/research-notes/mathematics.md#u03--the-logarithmic-deficit-for-empty-lattice-simplices) asks for the smallest affine rank supporting a set of a given size. In dimension five, how large can a set be if only constant selections of *p* vectors sum to zero, allowing repetitions? The [original stabilization theorem](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/zakharov/2026-12-15/) now has an [explicit Lean bound](https://github.com/graviterra/mathematics/blob/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/zakharov/threshold-2026-12-16/lean/TetraStereo/Combinatorics/ShortExactResult.lean#L103). For every prime *p* > T(106) the maximum equals the geometric quantity *L*(5). Its numerical value remains open.

**[Which results have precedents?](docs/research-notes/novelty/)** A short argument about empty lattice simplices appears to answer [a question published in 2025](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=16). Read [both directions of the proof](docs/research-notes/novelty/brief.md#1-a-proposed-answer-to-a-published-question), the earlier zero-sum bounds and the remaining priority checks.

## One measurement can do the work of three

Imagine two systems with 64 signs each. Five lamps each compare a pair of signs. Every lamp pattern you can see in one system also appears in the other. Even inspecting all ten signs behind the lamps leaves the systems indistinguishable.

**The pattern tells you where to look next.** If any lamp is lit, you can choose one extra sign to tell the two systems apart. Commit to the measurement locations beforehand and you need three. If all the lamps are off, every sign agrees and no measurement on that row can help.

[**Try the five lamps**](https://www.graviterra.org/stereolib#sl-probes) · [Check every measurement plan](docs/papers/matched-sign-probes.md) · [Read the underlying study](docs/research-notes/rankseven-note.pdf) · [Download the replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/rankseven.zip)

These are two specific mathematical systems with unobserved signs. In the [fully paired model](RING_STATUS.md#when-prediction-forces-a-cycle), a different result holds at every ring length. With at most four hidden binary dimensions, an affine rule that gets the whole pinned row right on **more than 9 out of 16** of the possible readings must be right on **all** of them.

### A binary counter hiding in subset sums

Give each position a weight and add up the weights of the positions you choose. Draw an arrow for every move that increases the total by one fixed step. Record which positions change on each arrow. If those patterns have binary rank r, a path can visit at most 2ʳ vertices. When no repeated total touches an arrow, **one path attaining that bound forces every arrow in the graph to act like a binary carry**. The [proof and local test](docs/research-notes/monophase-note.pdf) also explain what breaks when ties are allowed. [Reproduce the checks](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/monophase.zip)

## Can two different systems give every answer in common?

Picture seven lamps in a circle. Each lights up when its two neighbouring switches disagree. The number lit must be even, because one lap brings you back to the starting switch.

**You can reproduce every one of those 64 patterns without sharing a single switch.** Even the number of explanations stays the same. Each pattern has two, obtained by reversing every sign. In the linear sign model, seven is the first size where the cycle can be imitated this way. A [computer-assisted classification](docs/research-notes/seven-note.pdf) gives **exactly three families** at seven sites, counting rearrangements, exchanges within sites and sign changes together. The [smaller cases](docs/research-notes/unique-note.pdf) force a cycle.

**The lamps can tell you where to look even when they can’t tell you which system is running.** In [one exact example](docs/research-notes/probe-placement.md), seeing the lamp pattern first lets you choose **two** sites that settle it. Install sensors before the lamps come on and you need **all seven**. Whichever site you leave out, two rows agree at the six sensors and light exactly the same lamps.

[**Download the lamp experiment**](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seven-columns.zip) (extract and open `seven-lamps.html`) · [Three-page explanation](docs/research-notes/columns-note.pdf) · [Equations and proof scope](RING_STATUS.md#what-seven-sites-can-hide) · [Replay the calculation](validation/ring-chronology/check_seven_columns.py)

**[Explore the mathematics behind Stereolib](docs/research-notes/mathematics.md)** · Browse by question, from information loss and symmetry to the motion of knots and cages. Each entry identifies the model and the evidence behind the claim.

### The same four readings can hide 8, 12 or 16 signings

Try three lamps. The list of readings is always **000, 011, 101, 110**. Each lamp compares two signs. Reverse both signs behind a lamp and the reading stays the same. What happens when you ask linear equations to reproduce the list?

Across all **256** ways to fill in the hidden signs up to reversal, 32 tables work exactly. In 192 the equations allow extra ways to make two of the readings. In the remaining 32, one sign is shared across all three sites and the equations also admit **every odd reading**.

[**Try all 256 tables**](https://www.graviterra.org/stereolib#sl-three) · [See why there are three cases](docs/papers/three-sign-tables.md) · [What sharing a sign implies at any size](RING_STATUS.md#when-three-sites-share-a-sign)

## What can 512 identical answers hide?

Imagine a lamp that lights when two switches disagree. Flip both switches and the lamp stays the same. Now join two banks of switches and ask a harder question. If we allow any integer values that satisfy the linear constraints on the signs, must their sum stay even?

**Two systems give exactly the same 512 lamp patterns. Only one keeps the even-sum rule.** They even have the same real rank, binary rank and finite group. What distinguishes them is a particular element of that group, **0 or 8 modulo 16**. The odd sum appears only when we allow integer values beyond the signs +1 and −1. There is no extra lamp pattern.

[The general construction](docs/research-notes/join-note.pdf) works on any finite tree with an edge. Every proper connected piece can pass while the whole tree fails. It uses unobserved arms. **Does observing every arm rule out the failure?** That remains open.

[**See the calculation**](RING_STATUS.md#when-every-piece-passes) · [Download the four checks](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/join-parity.zip) · [How two bits identify a cut](docs/research-notes/two-bit-note.pdf)

## When must four reports agree?

On a drawing of one 96-carbon ring, take four different E/Z reports. In every column below, two letters are E and two are Z. Now look at the depth signs that the flat drawing hides.

| E/Z report | First depth signs at sites 1–8 |
| --- | --- |
| `ZZZEZEZZ` | `++++--++` |
| `ZEZEZEEZ` | `++--+--+` |
| `EZEZEZZE` | `++--++-+` |
| `EEEZEZEE` | `++++--++` |

**Only site 6 has an odd number of minus signs.** Mark the sites with odd counts. When the number of E letters at each site must be even, 32 different markings are possible. Requiring an even split of two E and two Z leaves 31.

The exception marks **2, 5, 6, 7 and 8**. All four reports must then agree at site 1. Of the 216 quartets that realize this pattern, 200 start with four E’s and 16 with four Z’s. These counts describe an ideal model in which the first sign of each realization is fixed to +.

[**Try all 32 patterns**](https://www.graviterra.org/stereolib#sl-quartets) · [Three-page argument](docs/research-notes/quartets-note.pdf) · [Check all 85,344 quartets](validation/ring-chronology/check_ring_quartets.py) · [General four-point bounds](docs/research-notes/limit-note.pdf)

**What if every report fixes its hidden signs up to reversal?** Put six signs around a loop. Compare each with the next. Flipping one sign changes two comparisons. Flipping all six changes none. For three to six sites, the cycle is the only structure in the linear sign model that gives every even report, each with just two opposite signings, up to symmetry. [Try the six signs](https://www.graviterra.org/stereolib#sq-ring) · [The special case of quadratic signs](docs/research-notes/algebra-note.pdf) · [Model and proof scope](RING_STATUS.md#how-far-from-a-cycle)

## Can six letters tell us more than eight?

On one flat drawing of a 96-carbon ring, **three different depth patterns give exactly the same eight letters**. A plus or minus records which way the first arm of each double bond points. We count a pattern and its complete reversal once.

| E/Z letters | First signs, sites 1–8 | Compare 1 and 2 | Compare 1 and 4 |
| --- | --- | --- | --- |
| `EZZZZZEZ` | `+-+-++++` | Opposite | Opposite |
| `EZZZZZEZ` | `+-+++--+` | Opposite | Same |
| `EZZZZZEZ` | `++-+-+--` | Same | Same |
| `EEZZZZZZ` | `+++-+-+-` | Same | Opposite |

Hide letters 2 and 7. Now all four rows fit **`E?ZZZZ?Z`**. Use the two questions you saved to compare the signs. Each answer pair picks out a different row and recovers both missing letters.

The same plan distinguishes **all 161 patterns** in this ideal drawing. Eight yes-or-no answers are optimal because seven can distinguish at most 128 possibilities. The comparisons assume access to the model’s depth signs.

[**Try the four rows**](https://www.graviterra.org/stereolib#sl-readings) · [Two-page proof](docs/research-notes/readings-note.pdf) · [Check all 10,584 plans](validation/ring-chronology/check_depth_readings.py) · [Ring geometry and general results](docs/research-notes/direct-note.pdf)

## Can a ring pass a test and still fail to close?

Try **EEZEZZEE** on a ring with eight double bonds. The first four letters must contain an even number of E’s for the ring to close. This string has three. Two drawings of the ring enforce exactly the same rule. Yet when we replace their depth constraints with an integer parity test, one drawing catches every impossible string and the other catches none.

| Eight-site drawing | Strings that close | Strings passing the test | False positives |
| --- | ---: | ---: | ---: |
| A | 128 | 128 | 0 |
| B | 128 | 256 | 128 |

[**Try the eight letters**](https://www.graviterra.org/stereolib#sl-parity) · [Check the calculation](docs/research-notes/parity-test.md) · [General classification with added sites](docs/research-notes/full-note.pdf)

## When a shortcut admits 8,160 extra answers

Two ideal drawings of the same ring allow **exactly the same 32 strings** of E and Z. Each letter describes one of the ring’s 32 double bonds. In this model, a string fits if the bonds can join up in space. What happens if we relax that requirement and check only whether certain sums are even or odd?

The parity test accepts 32 strings on one drawing and **8,192** on the other. One false answer starts with EZE repeated four times and ends with twenty Zs. Those Zs force the first three letters to agree. EZE fails immediately.

[Read the explanation](docs/research-notes/entropy-note.pdf) · [See the two checks](RING_STATUS.md#when-parity-forgets-ring-closure) · [Download the study](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-entropy.zip)

## One flexible choice saves six readings

Suppose a partial E/Z report belongs to one of two drawings of the same 384-carbon ring. You know the site numbers, but the drawing is missing. **How much must you read to fill in all 32 letters?**

| How you choose the sites | Fewest readings that always suffice |
| --- | ---: |
| Pick every site in advance | **16** |
| Pick nine in advance, then choose where to look next | **10** |

Start at site 4 and read every third site through 28. At most two reports fit. Read one place where they disagree. Changing just the reading at site 19 can move the deciding site from **12 to 3**.

[**Try the last reading**](https://www.graviterra.org/stereolib#sl-last) · [Two-page proof](docs/research-notes/last-note.pdf) · [Check all 766 reports](docs/research-notes/last-reading.md)

Both drawings allow all eight patterns at any three sites. Only all E and all Z occur in both complete lists. The result assumes exact readings in a fixed order. It recovers the letters, which can still describe multiple shapes.

## When eight readings tell us more than 21

A drawing of one 384-carbon ring allows **256 ways to label 32 double bonds**. Read the eight E/Z letters at sites 24 to 31 and you can fill in the whole report. Read the 21 letters at sites 3 to 23 and two answers still fit. The very next letter tells them apart.

[**Move the reading window**](https://www.graviterra.org/stereolib#sl-window) · [See both answers (PDF)](docs/research-notes/window-note.pdf) · [Proof and reproduction](docs/research-notes/ring-windows.md)

The [independent checker](validation/ring-chronology/check_ring_windows.py) tests all 1,024 consecutive stretches and all 32,640 pairs of reports. The starting site and direction must be known. Recovery here means identifying a complete E/Z report on this ideal drawing. Different spatial structures can share that report.

## Can a ring correct a copying error?

On a drawing of a 276-carbon ring, any seven of its 23 double bonds can carry any combination of E and Z. Read all 23 together and **only one complete report in 2,048 fits**. The requirement that the ring close turns the allowed reports into an error-correcting code.

| Try the same 23 letters on two drawings | Closest allowed reports |
| --- | --- |
| 23 sites | **One** answer changes letters 0, 4 and 18 |
| 24 sites, with Z appended | **Six** answers tie at four changes each |

On the first drawing, up to three copying errors can always be corrected if the site numbering is known. These are ideal mathematical models with high-precision coordinates. The [three studies](docs/research-notes/ring-codes.md) distinguish the written proof, the Lean results and the 3D replays.

**A report can pass every three-site test and still be impossible.** In a [64-site example](docs/research-notes/ring-codes.md#an-impossible-report), all 41,664 triples agree with some allowed assignment. Four letters together expose the contradiction. [Try hiding one letter](https://www.graviterra.org/stereolib#sl-four) · [How many sites does a parity rule need?](docs/research-notes/span-note.pdf)

**What does a single E or Z leave out?** Two equal depth signs give Z whether both point up or both point down. Keeping that distinction can change which whole-ring reports fit. [Try the seven-site test](https://www.graviterra.org/stereolib#sl-signs) · [See the checked equations](docs/research-notes/second-sign.md)

[**Try changing the letters**](https://www.graviterra.org/stereolib#sl-repair) · [Perfect codes on a single ring](docs/research-notes/flow-note.pdf) · [What pairwise tests miss](docs/research-notes/code-note.pdf) · [Inspect the proofs](docs/research-notes/ring-codes.md#what-lean-verifies)

## One distance distinguishes 16,777,216 shapes

A chain of thirteen rings has **16,777,216 possible shapes** in our geometric model. Every one gives a different distance between the two end carbons. We fix the heavy-atom bond lengths and angles, keep the atoms labelled and count each shape and its mirror together.

**How many digits would you need to tell two shapes apart?** In a shorter chain of nine rings, the two models below differ at junctions **1, 5 and 7**. Round to six decimal places and the difference disappears.

| Model | Hands at the eight junctions | Six decimal places | Seven decimal places |
| --- | --- | ---: | ---: |
| A | **S** S R S **S** R **S** S | 13.820749 Å | 13.820749**0** Å |
| B | **R** S R S **R** R **R** S | 13.820749 Å | 13.820749**2** Å |

These are exact calculations on synthetic coordinates. The larger count has no contact screen and makes no prediction of how many shapes could be isolated.

[**Reveal the seventh digit**](https://www.graviterra.org/stereolib#sl-distance) · [Study and Lean results](docs/research-notes/atom-distances.md) · [Read the proof](docs/research-notes/atom-note.pdf) · [Download the replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/atom-distances.zip)

## When should the first answer change the next question?

In a model of a substituted five-carbon ring, a minimum separation between atoms leaves 16 possible shapes. Measure two distances chosen in advance and even the best pair gives only **12 distinct answers**. Let the first reading determine the second pair and **all 16 shapes are distinguishable**. Before the separation test, both strategies need three readings.

[**Choose the second measurement**](https://www.graviterra.org/stereolib#sl-contact) · [Two-page guide](docs/research-notes/adaptive-note.pdf) · [See all four branches](docs/research-notes/atom-distances.md#can-the-first-answer-tell-you-what-to-measure-next) · [When adaptation saves effort](TetraStereo/Combinatorics/CertificateCost.lean)

## A chair and a boat can cast the same shadow

Even if you know every bond length and angle, an ideal six-membered ring has **three viewing axes** where a chair and a boat give exactly the same labelled projection. Tilt the view to see whether the coloured atoms lie on the same side of the other four or on opposite sides.

[![Chair and boat shown at an angle on either side of their common labelled projection. The coloured atoms lie on opposite sides of the plane in the chair and on the same side in the boat.](assets/chair-and-boat.svg)](https://www.graviterra.org/stereolib#sl-view)

**When is one view enough from every direction?** For generic placements of at least five labelled points in three dimensions, the graph of measured distances must stay connected after any three vertices are removed. That condition is also sufficient. The ideal chair shows why the generic placement hypothesis matters.

[**Tilt the view**](https://www.graviterra.org/stereolib#sl-view) · [What this means for sugars](docs/research-notes/all-views.md) · [Read the proof](docs/research-notes/view-note.pdf) · [Download the replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/all-views.zip)

## Two drawings agree at any three sites and disagree at all four together

Take two projections of the same 280-carbon ring. The positions of 277 carbons are identical. Choose any three of the four stereochemical sites and **every possible triple occurs once in both drawings**. Read the fourth site and the two sets of eight answers have no overlap.

The proof constructs rings that can encode a prescribed collection of mirror pairs of R/S, E/Z and M/P readings. Only three projected carbon positions need to vary. The example uses ideal geometry and coordinate differences far below experimental resolution.

[**Try all 32 choices**](https://www.graviterra.org/stereolib#sl-four) · [Read the study](docs/research-notes/mix-note.pdf) · [Download the replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/common-parity.zip) · [Hear the music connection](https://www.graviterra.org/stereolib#sl-music) · [Why two chords can tell rings apart](docs/research-notes/music-and-rings.md)

## One drawing admits 63 of 64 E/Z patterns

Take a drawing of a 72-carbon ring. The six double bonds are numbered. **Choose any five E/Z letters and the ring can close.** Choose Z at all six and the ends miss each other in depth. Reading just the projected carbon positions gives 412 candidate sign assignments across 63 patterns. Separate geometric checks establish which patterns occur.

The broader result is that one ideal projected ring can encode **any finite set of indexed E/Z patterns**. Even the number of depth-reversed pairs per pattern can be prescribed. The construction can use extra double bonds forced to Z. It assumes fixed atom correspondence and ideal geometry, and can require very high coordinate precision.

A second study finds sharp bounds for a different measurement. In a symmetric family of saturated rings, **six atoms** suffice to reveal a distinguishable mirror and **eight** to recover a single template. One pair agrees through seven atoms, even with its indexed R/S letters supplied.

[**What the two results mean**](docs/research-notes/projected-rings.md) · [Projection proof (PDF)](docs/research-notes/lift-note.pdf) · [Oriented shapes (PDF)](docs/research-notes/orient-note.pdf) · [Mixed R/S, E/Z and M/P replay](docs/research-notes/projected-rings.md#how-three-carbon-positions-control-a-whole-ring)

## Two ring shapes cover all 256 configurations

Start with the 18-carbon ring shown below. At each of the eight marked sites, a methyl group and a hydrogen can trade places. That gives 256 configurations. How many can fit the same ring shape?

[![The 18-carbon ring with eight methyl groups. A fixed ring shape fits 192 configurations. Its mirror fits another set of 192, with 128 shared and 64 unique to each.](assets/ring-shapes.svg)](docs/research-notes/ring-shapes.md)

Two attachment sites have just one carbon between them. With ideal bond lengths, tetrahedral angles and the specified distance limits, **no fixed ring shape can fit all four combinations** at those two sites. That rules out 64 configurations at once. We found a shape that fits all remaining 192. Its mirror supplies the missing 64.

**What changes when the ring can twist?** On an ideal diamond lattice with exact staggering, two configurations are impossible even though each subset of seven sites can be realized. Allowing the ring to twist restores both. The drawing above comes from one of them.

RDKit distinguished all 256 configurations, and OPSIN recovered each structure from its name. These checks leave experimental stability open.

[**See the two missing configurations**](docs/research-notes/ring-shapes.md#two-configurations-that-need-the-ring-to-twist) · [All 256 names](docs/papers/data/ring-flex/chemistry/molecules/names.tsv) · [Proof and coordinate checks](docs/research-notes/ring-shapes.md)

## How many sites reveal a mirror image?

In a constructed **720-site ring**, every comparison using products of up to six local signs gives the same average for the ring and its mirror. A particular set of seven sites separates them. Seven is the sharp limit for this mirror test under the specified ring rotations and reversals.

Branching changes the answer. On a cyclohexane with a tree of substituents, the first difference needs **11 sites**. The same result holds when the tree is attached to bromine instead. The key is which branches can exchange places.

[**How the test works**](docs/research-notes/symmetry-and-counting.md) · [720-site record](docs/papers/data/intrinsic-signs/chemistry/ring-720/record.smi) · [Branched-ligand proof (PDF)](docs/research-notes/intrinsic-forks-note.pdf)

## Two ring populations agree on every triple. Four draws tell them apart.

Imagine drawing molecules from two collections of the same carbon ring. Each of its nine double bonds can have one of two arrangements, **E** or **Z**. The ring has no marked starting point. You can rotate or reverse the numbering, but the same choice must apply to every molecule in a draw sequence.

[![One example sequence of four rings. For one, two and three draws, none of the 2, 21 or 382 patterns differ in probability. For four draws, 3,834 of 7,241 differ.](assets/ring-populations.svg)](docs/research-notes/ring-populations.md)

In these two synthetic models, **all 382 three-draw patterns have identical probabilities**. With four draws, more than half the patterns differ in probability. The diagram shows one of them. Each circle represents one molecule, with the nine double bonds shown in order.

**How far can this go?** For populations with rational weights, the exact joint probabilities for **10 independent draws** always determine the population up to a common rotation or reversal. The sharp bound falls to **8** for odd numbers of sites and **4** for odd prime powers, including nine. These are bounds on the information needed. Ten individual measurements cannot give the entire probability table.

[**Read the argument and reproduce the example**](docs/research-notes/ring-populations.md) · [Mathematical note (PDF)](docs/research-notes/dihedral-populations-note.pdf) · [Exact counts](docs/papers/data/dihedral-populations/chemistry/orders.tsv)

## One isotope changes E to Z without moving an atom

Place a single ¹³C label at either of two equivalent sites in the connectivity graph of a C₂₄H₄₀ cage. **One placement gives E, the other Z.** All 64 atomic coordinates stay fixed. The isotope changes which path takes priority at the double bond.

[![The two isotope sites and the four paths around the double bond.](docs/papers/data/crosslinked-alkene/balanced-sites.svg)](docs/papers/crosslinked-alkene-equal-arrivals.md)

In a related cage with alternating 11-bond and 3-bond paths, the rule predicted **E, Z, Z, E** for four successive label positions. RDKit reproduced that sequence outside the original sweep. Lean checks the interval arithmetic. The molecular reduction is a written argument. Synthesis and configurational lifetime remain open.

[**See the placement rule and coordinates**](docs/papers/crosslinked-alkene-equal-arrivals.md) · [Lean proof](validation/ring-chronology/CrosslinkedSpanWidth.lean) · [Molecular replay](validation/ring-chronology/check_crosslinked_span_widths.py)

## When two incompatible records become the same SMILES

Two partial observations of a C₄₆H₇₆ cage each permit **20 of its 40 configurations**. They have **zero configurations in common**. Their Standard InChIs differ, yet ordinary conversion to canonical SMILES in RDKit 2025.09.6 gives the same string for both, even with newer stereo perception.

| Conversion on this cage | Observations preserved |
| --- | ---: |
| Ordinary conversion with newer perception | 504 of 621 |
| Recovery from the original Standard InChI | **621 of 621** |

The distinction survives in the original identifier. The recovery tool uses it while leaving unknown sites unspecified. Newer perception preserved all 40 fully specified configurations in this test.

[**Try the conversion in your browser**](https://www.graviterra.org/stereolib-compare). Of 117 changed identifiers, 81 still allow exactly the original configurations. Each of the other 36 allows twice as many. [Verify the counts](validation/ring-chronology/check_partial_cage_exchange.py).

[**Compare the two records**](docs/papers/data/alkene-theta/partial-exchange.tsv) · [Method, controls and replay](docs/papers/partial-ring-stereochemistry.md)

## Explore the research

| Question | Finding |
| --- | --- |
| [Can ring constraints count solutions to a logic problem?](docs/research-notes/symmetry-and-counting.md#when-a-stereochemical-comparison-counts-solutions) | Yes. Linked cyclohexane chair records encode exact cover while preserving the number of solutions. A 101-rung example has **927,372,692,193,078,999,176** solutions. |
| [Can two records allow the same assignments but different probabilities?](docs/research-notes/ring-populations.md#same-possible-words-different-probabilities) | Both records allow **16** E/Z patterns. Only one can give all 16 equal probability under independent choices. |
| [Can a label pattern hide its handedness?](RING_STATUS.md#isotope-patterns-on-cubane) | Any three of four isotope groups on a model cubane can match their mirror. All four together cannot. |
| [How many shapes can share one E/Z label?](docs/papers/alkene-whitehead-stereochemistry.md) | One labelled skeleton admits at least **49** distinguishable polygonal embeddings at fixed E and another **49** at fixed Z. The count grows without bound across the family. |
| [Can a cage have a hand if every ring is unknotted?](docs/papers/six-vertex-cage-colours.md) | Yes. The right site labels distinguish its mirror. A [complete motion test](docs/papers/six-vertex-subgraphs.md) covers all simple six-site graphs with straight bonds, variable lengths and angles, and no fixed local hands. |
| [Which bends can coexist in a ring?](docs/research-notes/puckering-note.pdf) | Near a strictly convex planar ring with fixed side lengths, a nonplanar pattern is possible exactly when the nonzero bend signs change at least **four times** around the ring. |
| [Can the same motion become chiral throughout?](RING_STATUS.md#ring-bends-at-fixed-bond-lengths) | Marking one carbon in a five-site model removes the symmetry that made an intermediate shape achiral. The coordinates along the path stay identical. |
| [Can we recover a sugar ring from its name?](RING_STATUS.md#cyclic-sugar-names-and-mirror-symmetry) | All **8,256** fully specified reciprocal O-linked aldohexopyranose pairs received distinct names. Both the project reader and OPSIN recovered each graph. |

[**Browse the research notes by question**](docs/research-notes/) · [Full results and open problems](RING_STATUS.md)

## Try it yourself

From the repository root, verify that one ring shape fits 192 configurations and that adding its reflection gives all 256. The check uses Python’s standard library and takes its inputs from the deposited coordinates.

```sh
python3 tools/flexible_eighteen.py docs/papers/data/ring-flex/chemistry/eighteen.json
```

Look for `before_reflection` and `words` under `shared`. To compare the two nine-site populations, run

```sh
d=docs/papers/data/dihedral-populations/examples
python3 tools/stereo_orbit_law.py "$d/plus.txt" "$d/minus.txt"
```

The result includes `"first_difference": 4`. Replace `plus.txt` and `minus.txt` with `p.txt` and `q.txt` to see a pair that separates at **two** draws.

<details>
<summary>Try a Cahn–Ingold–Prelog (CIP) ligand comparison with RDKit</summary>

## Try a ligand comparison

Which direction around 1-octylcyclooctene has higher priority at the carbon bearing the octyl group? From the repository root, with Python and RDKit 2025.09.6, run

```sh
python3 tools/alkene_rule1a_reporter.py 'CCCCCCCCC1=CCCCCCC1' --bond 8 --end 8
```

Counting outward from that end, the paths first differ in **sphere 8**. The reader returns atom **15** as the higher-priority neighbour and writes a SMILES for an acyclic, single-bonded molecule whose tetrahedral assignment records the comparison. On the deposited ring-cis geometry, this endpoint choice gives **Z**. Entering from the other alkene carbon gives **E**. An explicit IUPAC ruling on this particular molecule remains open. [Source interpretation and geometry](docs/papers/octylcyclooctene-root-assignment.md) · [Reporter source](tools/alkene_rule1a_reporter.py)

The public census records both ends of the double bond in isotope-labelled derivatives of 226 hydrocarbon skeletons. Atomic number decided **332 of 452** comparisons. At the other **120**, symmetry exchanged the unlabelled carriers and direct isotope substitution distinguished them. Each row identifies the senior atom and how the decision was reached. [452 endpoint readings](docs/papers/data/alkene-endpoint-comparisons/tree.tsv) · [Replay](validation/ring-chronology/check_alkene_tree_reporters.py) · [Lean bound on direct isotope marks](TetraStereo/Combinatorics/AlkeneIsotopeCover.lean)

</details>

## Status

**December 14, 2026 · Universal chemical correctness for rings remains open.** The mathematical results above concern specific models of motion, symmetry and observation. The Cahn–Ingold–Prelog (CIP) evaluator has a separate proof obligation. On a [13-atom spiro example](validation/ring-chronology/OriginMetricSpiro.lean), changing where duplicate-atom distance is measured flips the final carbon from R to S.

## What is proved

**Ring geometry.** The [strip theorems](RING_STATUS.md#when-five-turns-cannot-coexist) cover a specified geometric model, including a size-dependent tolerance on local errors. The [bridge projection](RING_STATUS.md#three-bridges-sharing-two-caps) uses separate assumptions. Neither result establishes energy minima or experimental stability.

**Acyclic molecules.** For finite single-bond inputs of any size satisfying the formal charge, geometry and branch hypotheses, Lean proves the evaluator's outcome at every detected centre, including justified refusals. The theorem uses the evaluator's intermediate auxiliary descriptors. [Domain definition](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeDomain.lean) · [Whole-report theorem](TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeCorrectness.lean)

**Tetrahedral rings.** For the public `ringMolecularReportFromRaw?` entry point, Lean traces each requested reading through its ligand comparisons and recursive auxiliary assignments. The evaluator completes ordinary hydrogens, supplies selected pyramidal frames, and requires all admitted placements of unplaced P–H bonds to agree on the whole report. An agreed refusal is a result for that site. Conflicting placement reports cause the request to fail. [Public API and admission conditions](docs/ring-evaluator.md) · [Report theorem](TetraStereo/Engine/RingHydrogenReport.lean)

For every admitted pair of ligand directions in the formalized constitutional comparison, rebuilding the priorities with zero mass at each ring duplicate preserves the result, including ties. The Rule 1b distance convention for rerooted auxiliaries can affect the final descriptor. Establishing universal chemical correctness requires independent justification of the recursive priorities and when auxiliary assignments become available. [Rule 2 theorem and Rule 1b witness](RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question) · [Remaining chemical obligations](RING_STATUS.md#domain-and-remaining-work)

<details>
<summary>How we test whether an encoding loses stereochemistry</summary>

## When does an encoding preserve a configuration?

**Two realizations have the same configuration in a chosen motion model if one can move continuously to the other after a single permitted relabelling of the whole molecule.** For a constitution <i>G</i>, let <i>X</i><sub>G</sub> be the space of allowed labelled geometries.

> **𝒞(G) = π₀(X<sub>G</sub>) / Aut<sub>allowed</sub>(G)**

Here π₀ groups geometries joined by an allowed motion. The quotient identifies groups related by a permitted exchange of atoms. Each exchange must preserve the chemical labels and the motion constraints.

Both parts matter. A ring cannot pass from a knotted embedding to an unknotted one while its strands stay disjoint. In a rigid tetrahedral model of dichlorofluoromethane, exchanging the two indistinguishable chlorines identifies the mirror drawings. Use ³⁵Cl at one site and ³⁷Cl at the other, and the drawings have distinct configurations. RDKit reads them as **R** and **S**. [Examples and replay](RING_STATUS.md#testing-an-encoding-against-allowed-motions)

**This gives an exact test for information loss.** On a fixed finite constitution, compare “same configuration” with “same code.” A disagreement gives two geometries that the encoding incorrectly merges or separates. When the model, relabellings and code equality have effective descriptions by real polynomial constraints with algebraic coefficients, this question is decidable over **every allowed realization**, with no bound on ring count. Lean proves the connectivity and relabelling step. The general decision argument uses classical real algebraic geometry. Choosing which motions preserve configuration is the chemical input. [Argument and scope](RING_STATUS.md#testing-an-encoding-against-allowed-motions) · [Lean proof](TetraStereo/Combinatorics/ConfigurationSpaceCells.lean) · [Basu, Pollack and Roy](https://doi.org/10.1007/3-540-33099-2)

A five-ring example shows why the choice of what to encode matters. Observing opposite hands at **adjacent** junctions or at **nonadjacent** junctions records different site information. Both observations allow exactly the same six completed stereoisomers in the local-frame model. A code for possible completions can therefore merge these records. A code for the observed sites must distinguish them. [Five-ring derivation and replay](RING_STATUS.md#testing-an-encoding-against-allowed-motions)

</details>

## Use, verify and contribute

- **Run or inspect an evaluator.** Start with the request and replay guide, or go directly to the Lean entry points. [Evaluator guide](docs/ring-evaluator.md) · [Public API](TetraStereo/Engine/PublicAPI.lean)
- **Verify a checkout.** Run the two commands below from the repository root with Python 3.11+ and Git. They check the source inventory, imports, document links and unit tests. For a Lean proof, use the bounded single-module workflow with the pinned toolchain. [Build instructions](BUILDING.md) · [Module inventory](source-modules.json)
- **Review a chemical claim.** A molecule, its geometry or configuration, and the first comparison where your reasoning differs are enough to open a discussion. [Contribution guide](CONTRIBUTING.md) · [Open an issue](https://github.com/graviterra/stereolib/issues/new/choose)

```sh
python3 -B tools/check_source_tree.py
python3 -B -m unittest discover -s tests
```

## Citation and license

If you use the software, please cite Stereolib. For a specific result, also credit the paper or research note under its own title and author list. A proof citation should name the Lean declaration and a replay citation should identify the package and its checksum.

> Reale, M. (2026). *Stereolib: Machine-checked stereochemistry in Lean* (5170d33) [Computer software]. Graviterra. [Source snapshot, 15 December 2026](https://github.com/graviterra/stereolib/tree/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a).

GitHub’s **Cite this repository** button uses [CITATION.cff](CITATION.cff). The reference above and the BibTeX below identify a specific research snapshot. For a different revision, use the commit and date from your checkout.

```bibtex
@misc{reale2026stereolib,
  author       = {Reale, M.},
  title        = {{Stereolib}: Machine-checked stereochemistry in {Lean}},
  year         = {2026},
  howpublished = {Graviterra, computer software},
  note         = {Commit 5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a},
  url          = {https://github.com/graviterra/stereolib/tree/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a}
}
```

For example, a reference to the [atomic reconstruction theorem](https://github.com/graviterra/stereolib/blob/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L182) can name `TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial.atom_readout` and link to its [model assumptions](https://github.com/graviterra/stereolib/blob/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a/docs/research-notes/geometry/modes/README.md#reconstructing-a-ring-from-216-points).

Stereolib is distributed under the [Apache License 2.0](LICENSE). Retain applicable notices and follow any separate terms for third-party materials. The citation request is an academic courtesy. It adds no license condition.

M. Reale, Ph.D., directs the work at [Graviterra](https://www.graviterra.org/). Development and algorithm design are AI-assisted.
