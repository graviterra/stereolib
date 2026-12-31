# The mathematics behind Stereolib

[**One base for every ring**](one-base-for-every-ring.pdf) · [**What an optimal reading must forget**](what-an-optimal-reading-must-forget.pdf) · [Lean proofs and sources](https://github.com/graviterra/mathematics/tree/main/preprints/ring-readings/2026-12-16/)

Take four unit rods joined in a loop. Two readings at +1 and −1 recover its shape up to proper motion and the eight ring symmetries. Each reading alone loses information. With one continuous invariant reading, a gain limit of one and error of ±1.5, every optimum must ignore the shorter diagonal. The loss measures ambiguity in sorted squared diagonals.

[**One direction and four marks determine a spatial ring**](four-marks.pdf) · [Try a flip](https://www.graviterra.org/discoveries#four-marks) · [Proofs and data](https://github.com/graviterra/mathematics/tree/main/preprints/four-marks/2026-12-16) · [Lean theorem](../../TetraStereo/Combinatorics/UniversalMolFluxDepthRingPhysical.lean)

A drawing and 22 edge lengths admit **705,432** closed lifts. Only **2,730** avoid all unintended intersections. Each surviving lift is determined by one direction and four marked positions. Change one vertex at a time and the marks slide along a path. The two components each contain **1,365** lifts, with a maximum shortest distance of **44** flips.

**[Universal reconstruction from return counts](https://github.com/graviterra/mathematics/tree/main/preprints/reversible-reconstruction/2026-12-18/)** · [Original PDF, 16 December](universal-reconstruction.pdf) · [Hexagon 2612.04501](https://hexagonmath.org/2612.04501) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000304&version=1) · [Palomar archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-19-000304-v1%2Ff506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e)

Averaging tests reveals the reciprocal sizes of orbits. Sections 5.2 and 5.3 explain why an [optimal polynomial](../../TetraStereo/Combinatorics/UniversalMolPortOptimalReal.lean) gives a five-walk guarantee through 4,298 states and how [subgroup parity](../../TetraStereo/Combinatorics/UniversalMolPortDoubling.lean) raises it to 8,597.

### Split Langevin dynamics and Brownian switching

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 22 December 2026

In a split Langevin integrator, changing the timing of the two drift steps can change which initial velocities a position record can distinguish. In the exact model the [Gaussian law classification](../../TetraStereo/Engine/RingRotorSplitLaw.lean#L64) applies under the stated schedule regularity. With independent displacement noise, the [random exponent limit](../../TetraStereo/Engine/RingRotorSplitTransition.lean#L45) concerns the information conditional on the revealed schedule.

In the limiting Brownian model, the growing endpoint changes a Poisson number of times between ranges $c$ and $d$ with $0<c<d$. The mean is $\log(d/c)$, even conditional on the past at range $c$. [The law and its corollary](../../TetraStereo/Engine/RingRotorSplitSwitchBrownian.lean#L76) give probability $3/8$ that the endpoint differs when the range doubles. After completion the [optimal forecasts](../../TetraStereo/Engine/RingRotorSplitExtremaRank.lean#L133) use the largest turns and terminal sign. The [gain formulas](../../TetraStereo/Engine/RingRotorSplitSwitchRank.lean#L44) quantify how much each extra turn explains.

The [combined audit](../../TetraStereo/Engine/RingRotorSplitSwitchAudit.lean) checks theorem dependencies across 242 local imports. Its 243-module closure matches the archived replay. The [extended audit](../../TetraStereo/Engine/RingRotorSplitExtensionAudit.lean) covers 317 imports. It checks 3,575 theorem entries including private and generated declarations.

[The joint response law](../../TetraStereo/Engine/RingRotorSplitResponseProcess.lean) starts from weak convergence of the interpolated timing clock to Brownian motion. The information curve converges uniformly on compact positive intervals in distribution, jointly with the slope in L¹ and countably many fixed probes. The two probability spaces may differ. The [profile identity](../../TetraStereo/Engine/RingRotorSplitResponseIdentity.lean) connects the same marginal to sharp speed bounds. [Certified partitions](../../TetraStereo/Engine/RingRotorSplitProfileNewBlockPartition.lean) count actual half crossings and control two integrated estimates.

[Online stopping](../../TetraStereo/Engine/RingRotorSplitDepthNewIID.lean) has optimal leading mean cost 1/2 in units of squared log scale divided by increment variance, for the symmetric calibration and independent bounded centered increments specified there. Waiting for both opposed certificates has the same leading cost. [Full-record testing](../../TetraStereo/Engine/RingRotorSplitLaunchNewSwap.lean) uses an involution of the observations to attain minimax risk. [Two-frame identification](../../TetraStereo/Engine/RingRotorSplitLaunchNewPopulation.lean) concerns the joint law under nonzero first coefficients. The [retrospective law](../../TetraStereo/Engine/RingRotorSplitRetroLaw.lean) takes a functional clock limit as input. The [mean costs](../../TetraStereo/Engine/RingRotorSplitRetroMeans.lean) follow directly from the discrete walk.

The [current audit](../../TetraStereo/Engine/RingRotorSplitJointVelocityAudit.lean) covers 9,168 theorem entries in 1,236 imports. A separate kernel replay covers all 1,237 modules. The new results include [matrix visibility](../../TetraStereo/Engine/RingRotorSplitMatrixGram.lean), [finite Gaussian crossings](../../TetraStereo/Engine/RingRotorSplitArcRice.lean), [thinning of the limiting switches](../../TetraStereo/Engine/RingRotorSplitArcThin.lean) and [likelihoods of the entire drifted curve](../../TetraStereo/Engine/RingRotorSplitBiasNewLikelihood.lean). The [recording threshold](../../TetraStereo/Engine/RingRotorSplitWidthReporting.lean) and [precision and storage limit](../../TetraStereo/Engine/RingRotorSplitWidthPhysicalJoint.lean) use opposite extrema of a common timing walk. The [functional limit](../../TetraStereo/Engine/RingRotorSplitDonskerGlobal.lean) now follows from the bounded iid clock, and the [reciprocal schedule](../../TetraStereo/Engine/RingRotorSplitDonskerDual.lean) gives a deterministic comparison with storage. The [scalar radius](../../TetraStereo/Engine/RingRotorSplitStorageInterval.lean) places equality on the singular side for distinct visible levels. For a [rotating schedule](../../TetraStereo/Engine/RingRotorSplitMatrixPersistence.lean) the Gaussian [decoder](../../TetraStereo/Engine/RingRotorSplitMatrixOutput.lean) reads the corrected level at finite weighted width.

The [common-boost comparison](../../TetraStereo/Engine/RingRotorSplitBoostMolecule.lean) needs invariance along the boost and measurable solutions for the full and transverse baths. It does not need zero total force. In the non-Gaussian model, [finite-cost shifts form a subspace](../../TetraStereo/Engine/RingRotorSplitPowerShifts.lean). A [compactness argument](../../TetraStereo/Engine/RingRotorSplitDirectionHeavyRow.lean) and [one scalar test](../../TetraStereo/Engine/RingRotorSplitMatrixActual.lean) give [one decoder for all launches](../../TetraStereo/Engine/RingRotorSplitDirectionCusp.lean), even for unbounded rows. The [product-law dichotomy](../../TetraStereo/Engine/RingRotorSplitAffinityDichotomy.lean) holds for positive coordinate densities. The [full classification](../../TetraStereo/Engine/RingRotorSplitMatrixClassification.lean) proves equivalence inside that space and singularity outside it. [Exact exponents](../../TetraStereo/Engine/RingRotorSplitMatrixExponents.lean) include the harmonic boundary. The [global Hellinger bound](../../TetraStereo/Engine/RingRotorSplitBiasNewHSharp.lean) holds for all shifts with the cost capped at one. The proof of its lower bound uses [repeated observations](../../TetraStereo/Engine/RingRotorSplitBiasNewHBlock.lean). The [finite tests and rates](../../TetraStereo/Engine/RingRotorSplitBiasNewFEndpoint.lean) complement the [vector bound](../../TetraStereo/Engine/RingRotorSplitBiasNewVTail.lean). The [reported law comparison](../../TetraStereo/Engine/RingRotorSplitMatrixRotEnd.lean) handles the restarted planar suffix and projected cells. The [coupled force argument](../../TetraStereo/Engine/RingRotorSplitMatrixNoisyExperiment.lean) uses independent coordinate baths.

The [Brownian information proof](../../TetraStereo/Engine/RingRotorSplitBiasNewInformation.lean) calculates the loss from discarding the ultimate minimum time. The [binary precision bounds](../../TetraStereo/Engine/RingRotorSplitInversePrecision.lean) concern worst-case deterministic errors. [Two resolutions](../../TetraStereo/Engine/RingRotorSplitBiasNewBoth.lean) give all four comparison limits for independent binary clocks. The proof includes the [finite error bound](../../TetraStereo/Engine/RingRotorSplitBiasNewMolecular.lean) for the noisy molecular panel. For every positive reference drift the [square-root derivative](../../TetraStereo/Engine/RingRotorSplitBiasNewMetricDQM.lean) gives the same Fisher information. The [ordered root limit](../../TetraStereo/Engine/RingRotorSplitGapsOrdered.lean) assumes strict record inequalities for the limiting path. For finite spectral records with matching information, the [rotation estimate](../../TetraStereo/Engine/RingRotorSplitArcRotation.lean) and [sign-change limit](../../TetraStereo/Engine/RingRotorSplitArcTrajectory.lean) control individual transitions. The [record inequalities](../../TetraStereo/Engine/RingRotorSplitRecordsChain.lean) now hold almost surely and the [ordered switch list](../../TetraStereo/Engine/RingRotorSplitMarkedLaw.lean) converges jointly with the macroscopic observations. At both horizons the [conditional expected count](../../TetraStereo/Engine/RingRotorSplitLadderCombined.lean) tends in law to half the number of switches. [Infinite score projections](../../TetraStereo/Engine/RingRotorSplitLadderFull.lean) use the original bath. The [continuous fit](../../TetraStereo/Engine/RingRotorSplitLadderFit.lean), [uniform rotation bound](../../TetraStereo/Engine/RingRotorSplitBiasNewRUniform.lean) and [finite-panel limit](../../TetraStereo/Engine/RingRotorSplitMatrixAnchorLabels.lean) control the estimated velocities. The [strict ordering for an infinite grid](../../TetraStereo/Engine/RingRotorSplitKineticOrder.lean) contrasts with [recovery by a cluster](../../TetraStereo/Engine/RingRotorSplitMatrixStampComparison.lean) of exact positions at the delay. The [fitted paths, indicators and offsets](../../TetraStereo/Engine/RingRotorSplitCaptureMolecule.lean) converge jointly with the response marks. The probability of an [incomplete list](../../TetraStereo/Engine/RingRotorSplitCaptureExhaustive.lean) tends to zero. The proof includes [existence](../../TetraStereo/Engine/RingRotorSplitExistPath.lean) and [uniqueness in law](../../TetraStereo/Engine/RingRotorSplitExistUnique.lean) of the Brownian driver. The [signed drift transforms](../../TetraStereo/Engine/RingRotorSplitDriftPairMarginal.lean) and [lattice forecasts](../../TetraStereo/Engine/RingRotorSplitBiasNewLPredictor.lean) use the actual extrema. The results concern the stated mathematical observation model. They do not measure the quality of a physical simulation.

[Launch paper](https://github.com/graviterra/mathematics/blob/main/preprints/split-langevin/2026-12-22/revision-2/launch-transition.pdf) · [Brownian companion](https://github.com/graviterra/mathematics/blob/main/preprints/split-langevin/2026-12-22/revision-2/brownian-switching.pdf) · [Proof supplement](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/switch-proofs.pdf) · [Coverage by result](https://github.com/graviterra/mathematics/blob/main/preprints/split-langevin/2026-12-22/revision-2/claims.md) · [First edition replay guide](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/verification.md) · [First edition reproduction archive](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/reproduction.zip)

Permanent Palomar records cover [Brownian switching](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1), [prediction from switches](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1), [exact launches](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000198&version=1), [two noise scales](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000199&version=1) and [inverse readings](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000014&version=1).

### Twelve offsets determine a prime ring

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 21 December 2026

A binary ring of prime length is determined by the full twelve-offset parity table. The allowed changes are translation, multiplication by a nonzero step and a global exchange of colours. [Four offsets fail at infinitely many primes](../../TetraStereo/Combinatorics/FourLawYPrime.lean). The least universal even order is between 6 and 12. Whether six always suffice is open.

The proof [aligns the pair counts and selected triple frequencies](../../TetraStereo/Combinatorics/FourLawSZRegister.lean). The [first midpoint disagreement](../../TetraStereo/Combinatorics/FourLawSZShiftTriples.lean) then forces a difference at one of the aligned frequencies. For primes above 20, [one two-site calibration and the tables on distinct ten- and twelve-site sets](../../TetraStereo/Combinatorics/FourLawPublication.lean) suffice.

[Ten offsets suffice](../../TetraStereo/Combinatorics/FourLawRingProof.lean) at an odd prime if the primitive pair coefficient is nonzero. Lean derives the support condition and gives a direct test using the sum and sum of squares of the marks. The [eight-offset test](../../TetraStereo/Combinatorics/FourLawExtension.lean) uses an additional coefficient when the half-order is even.

[Six offsets suffice](../../TetraStereo/Combinatorics/FourLawRingSix.lean) when the nonempty centred minority has a multiplicative symmetry of order $h\ge 2$ with $h^4\ge p-1$, the quotient size is even, and the first two Fourier coefficients of the coset list are nonzero. The [test](../../TetraStereo/Combinatorics/FourLawCycSix.lean) concerns the reference alone. The [73-site example](../../TetraStereo/Combinatorics/FourLawCycExample.lean) verifies these hypotheses and proves recovery of its 18 marks against every rival.

The two tests use different groups. A symmetry of order $h$ [forces the pair coefficient to vanish](../../TetraStereo/Combinatorics/FourLawRingProof.lean#L60) at each frequency outside the multiples of $h$. At 73 sites the symmetry has order three. Frequency 2 vanishes on the full group, yet both required frequencies survive on the quotient. [Lean verifies the two conclusions together](../../TetraStereo/Combinatorics/FourLawRingProof.lean#L84).

[Manuscript](https://github.com/graviterra/mathematics/blob/1b70860bbd28ee1888ca6edba9241c22d09fe299/preprints/ring-order/2026-12-21/prime-rings.pdf) · [Proof entry point](../../TetraStereo/Combinatorics/FourLawRingProof.lean) · [Bounded replay and hashes](https://github.com/graviterra/mathematics/blob/1b70860bbd28ee1888ca6edba9241c22d09fe299/preprints/ring-order/2026-12-21/REPLAY.md) · [156 replayed additions](https://github.com/graviterra/mathematics/blob/1b70860bbd28ee1888ca6edba9241c22d09fe299/preprints/ring-order/2026-12-21/evidence/additions.txt)

### When decay turns into growth

A reading reports the number of starts and steps for which an odd number of six sampled positions are marked. The goal is to reconstruct a binary ring of any prime length from all such counts, allowing translation, a change of generator and a global exchange of colors.

For a nonconstant ring, [at most three starting sites](../../TetraStereo/Combinatorics/FourLawXOrigins.lean) fail a test using two modular sums. At a passing site, a [quadratic test](../../TetraStereo/Combinatorics/FourLawXIsolate.lean) selects one step among all nonzero steps. The remaining issue is competition from other starting sites. Lean proves [recovery for translated multiplicative cosets](../../TetraStereo/Combinatorics/FourLawXRecovery.lean) and [recovery when more than a quarter of the steps preserve the ring around a center](../../TetraStereo/Combinatorics/FourLawXResults.lean). The general prime question remains open.

The [29-site calculation](https://github.com/graviterra/mathematics/blob/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction/TURN.md) verifies the ranks and intervals outside Lean. The [conditional Lean theorem](../../TetraStereo/Combinatorics/FourLawXResults.lean) shows that those inputs force a minimum at step one and a return above the starting value at step three.

[Research note](https://github.com/graviterra/mathematics/tree/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction) · [490-module replay archive](https://raw.githubusercontent.com/graviterra/mathematics/849e29f7d2cba99411bce28a64657ae395f8e6de/preprints/ring-order/2026-12-16/direction/reproduction.zip)

### When does a six-site test recover a ring?

For a binary ring of prime length, the full table of six-offset parity counts pools all starts and steps. Repeated offsets are allowed. A [positive quadratic score](../../TetraStereo/Combinatorics/FourLawVWeighted.lean#L49) forces one rooted presentation. The [decoder](../../TetraStereo/Combinatorics/FourLawUExecute.lean#L24) tries both colors. It always succeeds [through length 13](../../TetraStereo/Combinatorics/FourLawUExecute.lean#L32) and for words with at most five minority marks, including the [five-mark case](../../TetraStereo/Combinatorics/FourLawUMultiplicity.lean#L49).

A separate sequence computed from a source word [either never increases or eventually grows without bound](../../TetraStereo/Combinatorics/FourLawWResults.lean#L19). Its growth is equivalent to decoder success. In the failure case, other presentations [reproduce the constant, singles and pairs](../../TetraStereo/Combinatorics/FourLawWPairs.lean#L43) at each target in both colors using signed weights with a bounded cost. Failure would leave uniqueness undecided. Six-site recovery for unrestricted primes remains open.

[Rooted test](https://github.com/graviterra/mathematics/tree/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/rooted) · [Decoder](https://github.com/graviterra/mathematics/tree/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/decoder) · [Return theorem and exact examples](https://github.com/graviterra/mathematics/tree/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/return) · [Proof archive](https://raw.githubusercontent.com/graviterra/mathematics/12775aef725c69c4f24aa3d25634d309a9feed75/preprints/ring-order/2026-12-16/return/reproduction.zip)

[**When pair correlations fail to select a direction**](https://github.com/graviterra/mathematics/tree/943bbcec5e03b5db2ca249381cd0ae8fa5c0d73e/preprints/ring-order/2026-12-16/selector) Lean characterizes failure by a [missing even character](../../TetraStereo/Combinatorics/FourLawQLaw.lean#L39) at every length above two. At safe primes p ≥ 7 this becomes a [fourfold dilation about a center](../../TetraStereo/Combinatorics/FourLawQDilation.lean#L51). Exactly [6p + 2](../../TetraStereo/Combinatorics/FourLawQCensus.lean#L27) labeled words have that symmetry. Six sites per reading recover all words at every safe prime, and both members of the [order-five collision](../../TetraStereo/Combinatorics/FourLawQSharp.lean#L36) are selectable.

After aligning colors, inequivalence among six-site ties at an odd prime can be witnessed by [at most two incompatible phase equations](../../TetraStereo/Combinatorics/FourLawQOrbitTest.lean#L55). The scanner still uses the complete parity table. The [all-primes constant](../../TetraStereo/Combinatorics/FourLawQBoundary.lean#L20) remains open. [Lean entry point](../../TetraStereo/Combinatorics/FourLawQResults.lean) · [Download the 392-module verification package](https://raw.githubusercontent.com/graviterra/mathematics/943bbcec5e03b5db2ca249381cd0ae8fa5c0d73e/preprints/ring-order/2026-12-16/selector/reproduction.zip)

[**Prime rings and the cost of identifying one word**](https://github.com/graviterra/mathematics/tree/bccb177e9323c94d4cf2b0b492e9aa20aded8d9e/preprints/ring-order/2026-12-16/prime) The earlier proof gives order 18 for every prime. The [later result](#twelve-offsets-determine-a-prime-ring) improves this to 12. For primes p ≥ 7, the [optimal budget of two independent stages](../../TetraStereo/Combinatorics/FourLawPBudget.lean#L43) is 12, 16 or 18 according to the factorization of p−1. The [cyclic threshold](../../TetraStereo/Combinatorics/FourLawPExact.lean#L66) quantifies over arbitrary rational channels. Binary words impose additional constraints.

A reference word can do better. The [eight-site theorem](../../TetraStereo/Combinatorics/FourLawPEight.lean#L40) requires an affine combination of pair correlations that isolates two possible steps on the reference alone. Lean verifies [the integer weights](../../TetraStereo/Combinatorics/FourLawPExample.lean) and [the gap at length 31](../../TetraStereo/Combinatorics/FourLawPResults.lean#L16). This earlier study bounded the universal even order between 6 and 18. The [twelve-offset theorem](#twelve-offsets-determine-a-prime-ring) lowers the upper bound to 12. [Complete proof archive](https://raw.githubusercontent.com/graviterra/mathematics/bccb177e9323c94d4cf2b0b492e9aa20aded8d9e/preprints/ring-order/2026-12-16/prime/reproduction.zip)

[**How many sites determine a binary ring?**](https://github.com/graviterra/mathematics/tree/0e937efd396e58fca244e1961b83042dc615da14/preprints/ring-order/2026-12-16/) The first order separating two rings is an exact [root multiplicity](../../TetraStereo/Combinatorics/FourLawPolynomial.lean#L59). The [prime-divisor bound](../../TetraStereo/Combinatorics/FourLawRank.lean#L47) sets a minimum. The [upper bound](../../TetraStereo/Combinatorics/FourLawFUpper.lean#L15) now holds in Lean for every positive length. For n > 1, the [sharpened estimate](../../TetraStereo/Combinatorics/FourLawPGlobal.lean#L25) puts the required order between ω(n)/2 and 45ω(n), where ω counts distinct prime divisors. The [Fourier proof](https://github.com/graviterra/mathematics/tree/f98774935d330d642ccd2d49e7cdc3f50d536113/preprints/ring-order/2026-12-16/fourier) uses [a Helly theorem for character equations](../../TetraStereo/Combinatorics/FourLawFHelly.lean#L18) to find one shift for all channels. [Complete archive](https://raw.githubusercontent.com/graviterra/mathematics/f98774935d330d642ccd2d49e7cdc3f50d536113/preprints/ring-order/2026-12-16/fourier/reproduction.zip)

**[Eighteen studies on distance, motion and reconstruction](geometry/)** extend this catalogue. The studies include a [sharp error bound in three dimensions](geometry/choice/) and a [four-comparison decoder](geometry/gauge/). The numbered catalogue and its literature review retain their original scope.

**277 results, examples and questions across 23 subjects.** How much can a few observations tell you about a whole structure?

On [one 21-carbon model](cages-note.pdf), five local orientations force two atoms to coincide. Release any one of the five and the structure fits. With longer strips the number of orientations you must check together can grow without bound. Require every nonbonded carbon pair to stay more than one bond length apart, and checks of two orientation signs at a time suffice. [See the exact thresholds](#group-w) or [download the strip experiment](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-theorems.zip) and open `turns.html`.

Even a perfect decoder can miss a distinction. In a [125-edge family](one-decoder.pdf), swapping two endpoints keeps the decoder output on every input while doubling or halving the number of integer lattice classes. [Download the experiment](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/one-decoder.zip) and open `swap.html` after extraction.

Take seven lamps in a circle. Each lights up when its two switches disagree. The number lit is always even. A second system can give all the same patterns, with the same number of explanations for each, without sharing any switches. [Follow the three-page calculation](columns-note.pdf) or [download the experiment](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seven-columns.zip) and open `seven-lamps.html` after extraction.

[Research library](README.md) · [Reproduction packages](packages/) · [Chemical scope](../../RING_STATUS.md) · [Project](../../README.md)

The [literature review](novelty/) compares all 277 entries at the linked snapshot with earlier work. It includes [corrections and scope notes](novelty/brief.md#6-qualifications-for-reading-the-catalogue) and [draft refinements](novelty/brief.md#5-proposed-refinements-from-the-review). Historical priority remains open.

## Beyond this catalogue

[Joint motion and ring observations](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/) connects a shared orientation, a common trajectory and a single witness for simultaneous returns. [Prime-period recovery](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-witnesses/2026-12-16/) gives an exact threshold for fixed observations on 210 sites. The [explicit prime cutoff in dimension five](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/zakharov/threshold-2026-12-16/) supplies a bound for the zero-sum stabilization problem. See the [named proof index](https://github.com/graviterra/mathematics/blob/4d25dc41a6e94b6792d01b787358a358416ae8ea/formalizations/THEOREMS.md) for the statements and assumptions.

## Where to begin

| Question | First stop |
| --- | --- |
| Can every ring close separately while the whole structure fails? | [A forced Z and a graph criterion](overlap-note.pdf) and [shared references in bridged rings](../papers/pascal-bridges.md) |
| When are checks on pairs of orientations enough? | [Two sharp distance thresholds](cages-note.pdf) and [the formal statements](../../TetraStereo/Combinatorics/HexagonResults.lean) |
| Can the same sign readings hide any finite abelian group? | [Prescribing all visible columns](mate-note.pdf), [the bipartite case](seam-note.pdf) and [permuting the endpoints](one-decoder.pdf) |
| Why can 64 legal inputs give 92 solutions? | [The first cost of uniqueness](centers-note.pdf), [28 unavoidable duplicates](triples-note.pdf) and [a graph on coefficient lengths](lengths-note.pdf) |
| Which groups fit inside an empty lattice simplex? | [Residues and cyclicity rank](reslift-note.pdf), [mixed prime powers](nine-note.pdf) and [the dimension-nine proof](sixth-note.pdf) |
| What remains when a progression nearly fills a binary cube? | [The three-quarter threshold](nonnested-note.pdf) and [gaps in a complete reading table](joint-note.pdf) |
| Can forecasts be almost perfect without being perfect? | [Three rates above 9/16](tennext-note.pdf) and [the stronger fully paired bound](sixcircuit-note.pdf) |
| How can one long path govern every move? | [A binary counter in subset sums](monophase-note.pdf) |
| Can two systems agree at every observed position? | [One extra measurement or three](../papers/matched-sign-probes.md) and [the different ranks](rankseven-note.pdf) |
| Can a linear system reproduce exactly four readings? | [Try every three-site table](../papers/three-sign-tables.md) and [the shared-sign test](port-note.pdf) |
| How can the same 512 readings and the same group give opposite answers? | [A distinguished element](join-note.pdf), [worked example](../../RING_STATUS.md#when-every-piece-passes) and [the two-bit cut test](two-bit-note.pdf) |
| Can you infer hidden structure from an exact table? | [The three seven-site families](seven-note.pdf), [the short example](columns-note.pdf) and [what changes if the hidden rules have low degree](algebra-note.pdf) |
| What do four cancelling binary inputs force? | [A sharp minimum and two dimension penalties](limit-note.pdf) |
| When can a ring be distinguished from its mirror? | [Seven or eight sites](intrinsic-signs-note.pdf) and [a unique extremal branched pair](intrinsic-forks-note.pdf) |
| Can the pattern decide where to measure even if it cannot identify the system? | [Two sites after seeing it, all seven before](probe-placement.md) |
| How many joint observations determine a probability law? | [Sharp bounds with one shared ring registration](ring-populations.md) |
| Which drawings can move into one another? | [Six vertices](../papers/six-vertex-subgraphs.md) and [bends near a convex polygon](puckering-note.pdf) |
| Can every final letter agree and the configurations still differ? | [An exact collision criterion](../papers/sparse-ring-inverse.md) |

## How to read this map

This is a guide to **91 standalone PDFs and 91 top-level papers and guides**, plus selected formal results from the engine. The unit is a mathematical question, so a row can group multiple related claims. The links identify where to check the hypotheses. The count includes familiar tools, computational examples and open questions. Historical priority needs a separate literature review. For a reading path through the overlapping simplex results, [the mixed-order ranges](nine-note.pdf) leave dimension nine open and [the ten-site argument](sixth-note.pdf) supplies that case.

A **Lean component** means part of the result has a formal statement or supporting lemma. A **written argument** may depend on a finite search. **Finite evidence** covers a specified example or enumeration. The labels identify evidence in the cited material and do not certify every sentence in a group. Chemistry statements use the cited model and software versions. Neither general IUPAC completeness nor experimental feasibility follows.

- [Hidden signs and the first failure of a cycle](#group-s) (23)
- [Four-point sums in binary algebra](#group-d) (6)
- [What one closed projection can encode](#group-c) (21)
- [Symmetry, correlations and common registration](#group-r) (11)
- [Graph actions and counting complexity](#group-g) (9)
- [Distances, shapes and music](#group-m) (8)
- [Reconstruction, precision and choosing what to observe](#group-v) (14)
- [Local shape, contacts and subdivision](#group-p) (6)
- [Straight-edge motion and embedded graphs](#group-t) (13)
- [Linked rings and alkene circuits](#group-l) (8)
- [Inverse problems for ring descriptors](#group-i) (11)
- [Chemical graph comparisons and formal algorithms](#group-h) (17)
- [From a molecular input to a complete report](#group-e) (12)
- [What survives a join?](#group-j) (21)
- [When three sites share a sign](#group-b) (9)
- [Which sign changes are really free?](#group-q) (7)
- [How many sign rows certify a class?](#group-f) (11)
- [Predicting signs and recognizing binary carries](#group-n) (19)
- [What an observed table reveals about an integer lattice](#group-k) (12)
- [How many hidden signs a real equation needs](#group-a) (12)
- [Residues, empty simplices and short zero sums](#group-u) (11)
- [When separate rings close but the whole structure cannot](#group-o) (7)
- [Ideal six-rings and the limits of local orientation tests](#group-w) (9)

### Connections to earlier mathematics

The simplex notes start from the barycentric subgroup description and an earlier question about cyclicity rank. The ten-site argument relies on a separate classification and finite computations. Check the support thresholds and the mixed-order construction separately. [Batyrev and Hofscheier on lattice polytopes and codes](https://arxiv.org/pdf/1309.5312#page=7) · [Abend and Schymura, Question 5.2](https://escholarship.org/content/qt49g6g85x/qt49g6g85x.pdf#page=16) · [Iglesias-Valiño and Santos, classification input](https://arxiv.org/pdf/1908.08933#page=3)

The ring tables use established algorithms on acyclic families of relations. The claims to examine are which cycle bases support those algorithms and what can fail when a shared witness is discarded. [Beeri, Fagin, Maier and Yannakakis on acyclic schemes](https://doi.org/10.1145/2402.322389) · [Yannakakis on acyclic queries](https://www.vldb.org/conf/1981/P082.PDF) · [Brault-Baron on acyclicity](https://doi.org/10.4230/LIPIcs.CSL.2012.137)

The strip constructions address a classical question about recovering a relation from small projections. They impose ideal bond lengths and angles throughout the exact model. [Gottlob on decomposability](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf) · [Global rigidity](https://arxiv.org/abs/1403.3742)

The two-bit result uses the cactus representation of Dinitz and Nutov. The sign argument identifies which splits qualify and computes the information carried by the third pairing. [Dinitz and Nutov on families of bisections](https://www.openu.ac.il/home/nutov/newmod.pdf#page=7)

The minimum range problem asks how few sums are possible. Dillon’s property asks when all sums occur. The notes use this distinction throughout. [Dillon’s property](https://arxiv.org/abs/2302.13922) · [Vanishing flats](https://arxiv.org/abs/2006.01941)

The cyclic deck argument credits a candidate proof for one binary subset. Read that dependency alongside the statements on several features, reversal and mirrors. [Babanskyy, candidate argument for one binary subset](https://hexagonmath.org/pdf/2610.00616v1) · [Cyclic triple correlations](https://arxiv.org/abs/math/0603415) · [Simon on reconstruction of colourings](https://publications.rwth-aachen.de/record/698365)

The joint population theorem concerns rational reference weights on arbitrary finite actions. Generic reconstruction and reconstruction on cyclic groups provide useful comparisons. [Pebody on finite abelian groups](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/reconstructibility-of-finite-abelian-groups/AC34CE37E4EADC905C023A24E93C9951) · [Reconstructing under group actions](https://math.unl.edu/faculty/Radcliffe/Group.pdf) · [Generic dihedral orbit recovery](https://arxiv.org/abs/2408.09599)

The six-vertex argument combines two earlier types of invariants. The proposed count of 28 needs comparison with the published bound of 30 for the same graph convention. [Calvo on polygonal isotopy](https://arxiv.org/abs/math/9904037) · [Shinjo and Taniyama on graph homology](https://doi.org/10.1016/S0166-8641(03)00101-9) · [Glushak, page 2, item m](https://www.mathnet.ru/links/7437846a519f593567f379fb4b7da624/rm9227_eng.pdf#page=2)

The convex-ring converse adds length constraints and exact zeros to a question about sign variation. The local tetrahedral routing test uses an earlier graph embedding theorem. [Sign variation and total positivity](https://arxiv.org/abs/1503.05622) · [Tabachnikov on polygonal four-vertex theorems](https://jasoncantarella.com/downloads/The%20American%20Mathematical%20Monthly%202000%20Tabachnikov.pdf) · [Rubber bands and convex embeddings](https://www.math.ias.edu/~avi/PUBLICATIONS/ABSTRACT/LLW88.pdf)

A cycle product is familiar in signed graph theory. The molecular constructions specify which switches are permitted. The directional-bond study builds on a documented example in the format specification. [Signed graph switching](https://people.math.binghamton.edu/zaslav/Tpapers/vvs.pdf) · [OpenSMILES](https://opensmiles.org/opensmiles.html)

## Group S

**Hidden signs and the first failure of a cycle**

Can two mechanisms agree on every observation and even on how many explanations it has?

### S01 · A cycle can be imitated starting at seven

One equation on 14 signs gives every even seven-bit reading exactly twice, with the two solutions related by a simultaneous flip. Every pair of slots can agree and disagree. The cycle classification through six makes seven minimal for at least three sites.

_Lean component + Written argument + Finite evidence_ · [Columns PDF](columns-note.pdf) · [Unique PDF](unique-note.pdf) · [ContactSeven](../../TetraStereo/Combinatorics/ContactSeven.lean)

### S02 · Six rows are necessary and sufficient

Six solutions distinguish all 14 columns up to sign. Five would omit two distinct four-bit columns whose XOR must vanish. The obstruction works for 2ᵈ−2 columns with even rows.

_Written argument + Finite evidence_ · [Columns PDF](columns-note.pdf)

### S03 · Composing the exception

The chain code has a two-sided inverse retaining a terminal sign. Dropping it identifies exactly global reversals. One terminal-bit difference factors as a product along the chain.

_Lean component_ · [ContactSevenChain](../../TetraStereo/Combinatorics/ContactSevenChain.lean) · [Columns PDF](columns-note.pdf)

### S04 · Classification through six

For paired readings of a real sign section with unique lifts up to reversal, only signed cycles occur at 3–6 sites. The six-site reduction has 928 orbits and 493,457 search states.

_Written argument + Finite evidence_ · [Unique PDF](unique-note.pdf)

### S05 · Quadratic rigidity through eight

After switching and pinning, quadratic arm bits force a cycle through eight sites. A quadratic exception needs at least nine sites and binary excess at least six. The seven-site example has a degree-six arm.

_Written argument_ · [Algebra PDF](algebra-note.pdf) · [Columns PDF](columns-note.pdf)

### S06 · A bounded search for simple sign rules

A reduced quadratic exception with excess t has n ≤ 3t−3. A smallest one under a fixed cap has n ≤ 2t−2. An affine half of the arms forces excess at least four in a noncycle.

_Written argument_ · [Algebra PDF](algebra-note.pdf) · [Limit PDF](limit-note.pdf)

### S07 · Local replacement by exact covers

At a cut, matching magnitudes need only cover compatible readings exactly once. The unique distinct-magnitude four-site block giving one parity class at one nonzero level admits two incompatible shortenings in a minimal exception.

_Lean component + Written argument + Finite evidence_ · [Rigid PDF](rigid-note.pdf) · [ContactReplacement](../../TetraStereo/Combinatorics/ContactReplacement.lean)

### S08 · How an exception can repeat weights

In a smallest noncycle a magnitude can occur on at most n−2 sites. Three identical magnitude pairs need at least eleven sites. Related cuts need at least four common levels, or eight in the stated distinct 3-by-4 case.

_Lean component + Written argument + Finite evidence_ · [Rigid PDF](rigid-note.pdf) · [ContactArrows](../../TetraStereo/Combinatorics/ContactArrows.lean)

### S09 · Integer tests for unique lifts

If a fully observed unique even-word section loses parity on taking integer points of its span, its reduced forest needs at least seven trees, at least three extra binary dimensions and real dimension at least n+4.

_Written argument_ · [Unique PDF](unique-note.pdf) · [Limit PDF](limit-note.pdf)

### S10 · Can unique lifts lose global parity with every arm observed?

At seven sites the classification excludes parity loss. Through ten sites a failure would require binary excess at least four. A hidden-arm construction loses parity even with unique visible lifts. It does not cover all even words once the hidden arms are paired too.

_Written argument_ · [Columns PDF](columns-note.pdf) · [Seven PDF](seven-note.pdf) · [Unique PDF](unique-note.pdf) · [Direct PDF](direct-note.pdf) · [Paired PDF](paired-note.pdf) · [Join PDF](join-note.pdf)

### S11 · Six-row obstruction to odd halving

When every pinned solution has even weight, six rows with even columns and total weight not divisible by four require at least sixteen arms. A missing antipodal class allows a signed half-sum. This is separate from the six sample rows in the seven-site example.

_Lean component_ · [ContactSixRows](../../TetraStereo/Combinatorics/ContactSixRows.lean) · [Unique PDF](unique-note.pdf)

### S12 · How wide can one slice be?

A nonzero function of Walsh degree at most d supported on one affine slice of a sign cube forces the defining equation to involve at most 2d coordinates. Thus a plane in a k-plane cover with a point covered only by that plane uses at most 2(k−1) coordinates. This bound follows from the Linial–Radhakrishnan theorem. Fix the unused coordinates where the function is nonzero. The remaining polynomial has degree at most d and lies on a hyperplane with every coefficient nonzero. Apply the theorem in those coordinates. For the cover, multiply the other k−1 forms.

_Lean component_ · [ContactSlices](../../TetraStereo/Combinatorics/ContactSlices.lean)

See the earlier theorem in [Linial–Radhakrishnan, restated as Theorem 4](https://arxiv.org/pdf/2310.13277#page=2) · [Linial and Radhakrishnan (2005)](https://doi.org/10.1016/j.jcta.2004.07.012)

### S13 · All seven-site families

On seven paired sites, sign points of real linear subspaces giving one opposite pair per even report and none per odd report fall into exactly three classes under switches, arm exchanges and site permutations. These are the cycle and two hyperplanes. The classification uses a written reduction and exhaustive search, with no cutoff on coefficient size.

_Written argument + Finite evidence_ · [Seven PDF](seven-note.pdf) · [Columns PDF](columns-note.pdf)

### S14 · Can you recover the pairing from just the weights?

For each of the two exceptional lists of fourteen magnitudes exactly sixteen matchings of labelled arms fit. They differ by exchanging equal weights. The unordered weight pairs are forced in each example.

_Finite evidence_ · [Seven PDF](seven-note.pdf)

### S15 · An Euler trail forces the cycle

Make a graph with coefficient magnitudes as vertices and paired sites as edges. An Euler trail forces a signed cycle under the unique parity assumption. With two trails and four distinct endpoint magnitudes the two nontrivial rows force at least four common links between maximal fixed sets.

_Written argument_ · [Seven PDF](seven-note.pdf)

### S16 · Sharp degree under composition

Pair independent antipodal factors of at least four rows each into n sites. Assuming unique even reports up to reversal, m factors force degree at most n−2m+1 for every pinned arm in independent report bits. A chain of m seven-site copies reaches 5m+1. Lean checks the local functions and chain identities.

_Lean component + Written argument_ · [Seven PDF](seven-note.pdf) · [ContactSevenChain](../../TetraStereo/Combinatorics/ContactSevenChain.lean)

### S17 · One circuit decides which connections work

A four-port block has two fixed transitions. After pairing ports across copies, unique even lifting is equivalent to one alternating circuit of transitions and pairs. Every connected four-regular multigraph can occur. The span has dimension 13 per copy.

_Written argument_ · [Seven PDF](seven-note.pdf)

### S18 · Interlacing changes the inverse degree

Follow that single circuit. Each block name appears twice. If any two names alternate, the maximum pinned degree is exactly eight. If none do, it is exactly six.

_Written argument_ · [Seven PDF](seven-note.pdf)

### S19 · Detecting loss of parity by congruences

After switching to include the all-positive row, an odd annihilator modulo eight exists exactly when half the weight modulo two is linear on the negative indicators. A failure gives an explicit odd integer point. Passing modulo eight alone is inconclusive. Existence modulo every power of two suffices.

_Written argument_ · [Seven PDF](seven-note.pdf)

### S20 · No rank gap at excess three through ten sites

The binary excess t is the rank of all negative indicators over the two-element field minus the number n of sites after switching. At t = 3 and n ≤ 10 the real sign span has dimension n+3. Any loss of integer parity through ten fully observed sites requires t ≥ 4. Lean covers local six-row lemmas. The ten-site exclusion uses the two doubled-label plane types.

_Lean component + Written argument + Finite evidence_ · [Seven PDF](seven-note.pdf) · [Paired PDF](paired-note.pdf) · [ContactSixRows](../../TetraStereo/Combinatorics/ContactSixRows.lean) · [ContactSextetMatch](../../TetraStereo/Combinatorics/ContactSextetMatch.lean)

### S21 · A size bound using only free subdivisions

For a unique direct realization at fixed binary excess t, only finitely many sites remain after suppressing freely reversible shared signs. Suppression preserves the integer parity question. At t = 3, Theorem 4 of the seven-site paper gives 231 sites and [Theorem 7 of the paired study](paired-note.pdf) reduces the bound to **145**. Lean supports a cover lemma used in the argument.

_Lean component + Written argument_ · [Seven PDF](seven-note.pdf) · [ContactSlices](../../TetraStereo/Combinatorics/ContactSlices.lean)

### S22 · A product constraint for two lists

Every site joins two independent antipodal linear sign families A and B. If their componentwise products cover one parity class uniquely up to reversal and A has 2k rows, the length is at most 2k. At k = 8 and length at least twelve, only identity and global reversal preserve B by sign changes.

_Written argument + Finite evidence_ · [Seven PDF](seven-note.pdf)

### S23 · A twelve-arm obstruction

For two independent antipodal linear sections with corresponding arms paired across the two lists, suppose every even twelve-bit reading lifts uniquely up to reversal and no odd reading occurs. If the first list has sixteen rows, every integer point in its real span has even sum.

_Written argument + Finite evidence_ · [Seven PDF](seven-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group D

**Four-point sums in binary algebra**

What must survive when four inputs cancel? The same problem can be asked of any vector-valued binary function.

### D01 · A sharp lower bound on the range

For k effective output bits, no nonzero combination affine, the outputs on four inputs of XOR zero have at least N = 1+k(k+1)/2 distinct sums. Equality is attainable for m ≥ k+1 input bits.

_Lean component + Written argument_ · [Limit PDF](limit-note.pdf) · [ContactDillon](../../TetraStereo/Combinatorics/ContactDillon.lean)

### D02 · The price of one or two fewer inputs

For k ≥ 5 the exact minima at m=k and m=k−1 are N+1 and N+5. Five effective outputs give 16, 17 and 21 across the three regimes.

_Written argument + Finite evidence_ · [Limit PDF](limit-note.pdf)

### D03 · The missing eighth value

Three effective outputs miss at most one four-point sum. Missing one forces a specific pattern on a four-dimensional input slice after the allowed changes. Four lifted solutions also give a lattice halving test.

_Lean component + Written argument + Finite evidence_ · [Unique PDF](unique-note.pdf) · [ContactFourPoint](../../TetraStereo/Combinatorics/ContactFourPoint.lean)

### D04 · Algebra of dependencies between plane equations

The dual defect is a quotient of the cube of an augmentation ideal. The note characterizes its trilinear forms, relates the product to a common radical and detects defects using linear and quadratic components.

_Lean component + Written argument_ · [Algebra PDF](algebra-note.pdf) · [ContactWedge](../../TetraStereo/Combinatorics/ContactWedge.lean)

### D05 · First possible defects and products

A nonzero defect needs at least 4 inputs, 6 effective outputs and 14 extra sums above N. A nonzero product first needs 5, 20 and 889 respectively. The last two optima need different examples.

_Written argument + Finite evidence_ · [Algebra PDF](algebra-note.pdf)

### D06 · Four balanced reports can force unanimity

On one eight-site drawing, four distinct reports of even column parity produce 32 hidden patterns. Requiring two E and two Z in every column leaves 31. The omitted case forces agreement at site 1 in all 216 quartets.

_Finite evidence_ · [Quartets PDF](quartets-note.pdf) · [Direct PDF](direct-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group C

**What one closed projection can encode**

A letter compares two signs locally. Their depths must also sum to zero around the whole ring.

### C01 · Prescribing every word and its multiplicity

For any list of nonnegative counts on p-bit words, one ideal projected perimeter realizes twice each count, paired by depth reversal, with additional output sites fixed to Z. All-zero counts mean inconsistency.

_Written argument_ · [Lift PDF](lift-note.pdf) · [Projected Alkene PDF](projected-alkene-note.pdf)

### C02 · The first single forbidden word

In the model with at least two sites and no extra sites, a single missing word is possible exactly from six sites onward. At five the largest proper support is 30. A 72-carbon example realizes 63 words in 206 reversal pairs.

_Written argument + Finite evidence_ · [Lift PDF](lift-note.pdf)

### C03 · Cost of universal closure

For N = 2ᵖ requested words the worst required number of sites grows between (1−o(1))√N and (2+o(1))√N. Separate bounds control the largest integer coefficient.

_Written argument_ · [Lift PDF](lift-note.pdf)

### C04 · Pairwise constraints versus one perimeter

For an affine table, the least number of hidden switches per reading in the pairwise model is the generator basis load b(C). A two-edge parity description has the dual criterion b(C⊥) ≤ 4.

_Written argument_ · [Code PDF](code-note.pdf)

### C05 · A linear separation of local and global models

Simplex words of rank r require arity r in the pairwise model yet admit one reversal pair per word on a single ring. A separate family has exponentially many words and linearly growing required arity.

_Written argument + Finite evidence_ · [Code PDF](code-note.pdf)

### C06 · When a single difference per site suffices

A linear table can be the support of one homogeneous equation on ternary differences exactly when its generator matroid is regular. Equivalently its systematic generator can be signed to a totally unimodular matrix.

_Written argument + Finite evidence_ · [Sparse PDF](sparse-note.pdf)

### C07 · The cost of nonregularity

A difference-only cover of a nonregular code needs at least six false positives. The first optimum has length 11 and a unique target up to permutation. The seven-site simplex alone needs seven extras. Two signs remove them.

_Written argument + Finite evidence_ · [Sparse PDF](sparse-note.pdf)

### C08 · Sparse label sets still close directly

A difference-basis construction gives an equation on the original arms for affine tables with n at least a constant times (1+k)·2^(5k/11)/log₂(2+k), where k is rank. The argument includes a Sidon-set covering bound.

_Written argument_ · [Sparse PDF](sparse-note.pdf)

### C09 · How much four-site information is necessary?

For binary labels including zero of density 1/2+ε, put m=floor(log₂(1/ε)). Beyond all triples, at most 2^(m−1)−m independent four-site checks suffice, sharply. The first two thresholds are 5/8 and 9/16.

_Written argument_ · [Span PDF](span-note.pdf)

### C10 · Completing by independent missing labels

Above half density, max(0,m−2) independent missing labels suffice to generate all checks by triples, sharply at each size. At half density a spanning set needs at most k−2, sharp for k ≥ 4. Temporary labels can be eliminated.

_Written argument_ · [Span PDF](span-note.pdf)

### C11 · Reusing sites to enforce many checks

Disjoint reservations leaving at most two endpoints per check permit direct closure under the stated odd-size condition. Any syndrome with d independent checks works once n ≥ C d log(2d).

_Written argument_ · [Span PDF](span-note.pdf)

### C12 · Perfect codes on one ring

With at least two sites, every affine binary perfect code and every translate of the extended binary Golay code has a realization on exactly its original sites. So do nonempty affine tables of dimension or codimension at most six, including lengths through 13.

_Written argument + Finite evidence_ · [Flow PDF](flow-note.pdf)

### C13 · Extremal check congestion

Over all generator ranks five and six the respective worst minimum column loads of a parity-check basis are three and four. The note also isolates the exceptional sign-discrepancy cases.

_Written argument + Finite evidence_ · [Flow PDF](flow-note.pdf)

### C14 · How complex must each hidden function be?

For random linear tables of fixed rate, the size of the union of the Walsh supports of the lift functions has order n²/log n even with unrestricted extra sites. The note also gives degree and support bounds for particular constructions.

_Written argument_ · [Walsh PDF](walsh-note.pdf)

### C15 · Twelve frequencies instead of eleven

A rank-nine example uses twelve frequencies to cover 32 site labels and proves eleven insufficient. The 512 allowed coordinate models have unrestricted three-site readings.

_Written argument + Finite evidence_ · [Walsh PDF](walsh-note.pdf)

### C16 · How long a list can always fit?

For fixed c < 3/11 with c positive and large n, any list of up to (1+c)n distinct words is the exact output of a real linear section of paired signs. There is also a rational subspace covering argument.

_Written argument_ · [Entropy PDF](entropy-note.pdf)

### C17 · All possible surviving parity checks with free sites

For an arbitrary nonempty table, its attainable projected integer spans with a free extension are exactly the subspaces between the span of word differences and the space vanishing at fixed sites. The maximal choice controls all large subsets together.

_Written argument_ · [Full PDF](full-note.pdf)

### C18 · Prescribing loss on the original coordinates

A direct realization can retain any intermediate parity space for affine tables with n ≥ C d log(2d). A separate block construction permits arbitrary combinations of lost checks when participating blocks have size at least eight.

_Written argument_ · [Direct PDF](direct-note.pdf)

### C19 · Same observations, radically different integer tests

Two eight-site sections give exactly the same 128 even words. Integer relaxation gives 128 versus 256. One drawing has multiple lifts. On another 32-site pair unique lifts coexist with 32 versus 8,192 parity words.

_Written argument + Finite evidence_ · [Direct PDF](direct-note.pdf) · [Entropy PDF](entropy-note.pdf)

### C20 · Asymptotically large loss survives local tests

At fixed positive rate, connected codes can have unique lifts and strikingly different projected integer spans. Further constructions give linear dual distance and an asymptotically full projection on every large subset under the stated bounds.

_Written argument_ · [Full PDF](full-note.pdf) · [Entropy PDF](entropy-note.pdf)

### C21 · One edit can flip a four-kind constraint

Changing three projected methylene positions interchanges the two parity classes of a tetrahedron, alkene, allene and cumulene. Every three-site table agrees. The note treats mixed alphabets and shared depth choices.

_Written argument + Finite evidence_ · [Mix PDF](mix-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group R

**Symmetry, correlations and common registration**

How many features have to be compared using one choice of origin, direction or atom correspondence?

### R01 · How many draws identify a ring population?

For a rational reference distribution on any finite dihedral action, exact joint orbit laws identify it against real competitors. Sharp worst-case orders are 10 over all sizes, 8 over odd sizes and 4 over odd prime powers. These are moment orders, not sample sizes.

_Written argument + Finite evidence_ · [Dihedral Populations PDF](dihedral-populations-note.pdf) · [Ring populations](ring-populations.md)

### R02 · A mirror needs seven signs, a pair eight

For the specified signed dihedral action, a mirror can require order seven and an arbitrary pair order eight. A 720-site mirror attains seven. Ordinary binary decks up to rotations and reflections also have sharp universal order eight in the reconstruction study.

_Written argument + Finite evidence_ · [Intrinsic Signs PDF](intrinsic-signs-note.pdf) · [Orient PDF](orient-note.pdf) · [Symmetry and counting](symmetry-and-counting.md)

### R03 · Odd observations and simultaneous cyclic recovery

Odd cyclic correlations through three detect a shift to the mirror. Through seven they recover a binary array unless both admit mirror shifts, with the precise alternative in Theorem 3. All correlations through four align multiple features by one shift.

_Written argument_ · [Intrinsic Signs PDF](intrinsic-signs-note.pdf)

### R04 · A unique hardest pair on a branched substituent

On a complete binary fork of height h, the largest first separating order is h+1. Exactly one unordered pair attains it. Its ordered leaves are a Thue–Morse prefix and complement. Path averages become Walsh coefficients.

_Written argument + Finite evidence_ · [Intrinsic Forks PDF](intrinsic-forks-note.pdf)

### R05 · Composing local and global orders

For the specified cells of order p, cyclic outer registration gives sharp pair and mirror bounds 4p and 4p−1. Two cosets give 8p for a pair. The mirror bound is 8p−1 for even p and max(7p,8p−5) for odd p.

_Written argument_ · [Composite Rings PDF](composite-rings-note.pdf)

### R06 · When four entire features are indispensable

The least worst-case number of scalar tracks proving nonregistration is 1 for one site, 2 for primes, 3 for higher prime powers or twice an odd prime, 4 otherwise. Binary tracks suffice. Twelve is the first four-track length.

_Written argument + Finite evidence_ · [Cyclic Registration PDF](cyclic-registration-note.pdf)

### R07 · Spacing can delay the first local difference

If unoriented window multisets first differ at width d, uniformly spacing old symbols k apart with one common filler moves the first difference to 1+k(d−1). The filler can already occur.

_Written argument + Finite evidence_ · [Registration Distance PDF](registration-distance-note.pdf)

### R08 · Generic and exact reconstruction are different tests

The population questions quantify over rational inputs, including exceptional ones, while the binary questions constrain the alphabet. Generic recovery for real signals cannot alone settle the sharp worst cases.

_Written argument_ · [Dihedral Populations PDF](dihedral-populations-note.pdf) · [Intrinsic Signs PDF](intrinsic-signs-note.pdf)

### R09 · The smallest isotope support on cubane

In the binary vertex-layer model, chirality requiring all four distance layers needs ten marks. A 4+2+2+2 distribution attains it. Erasing any entire layer restores a mirror match.

_Written argument + Finite evidence_ · [Cubane Isotope Chirality PDF](cubane-isotope-chirality-note.pdf)

### R10 · Large order of a mirror correspondence

Directed cyclic branched glucans admit mirror tests via residue and branch types. In families of alternating D/L rings even the shortest order of a returning mirror correspondence grows without bound.

_Written argument + Finite evidence_ · [Glycan Mirror PDF](glycan-mirror.pdf)

### R11 · Graph-to-name inversion for cyclic sugars

For two decorated aldohexopyranose residues the reader treats 128 choices per residue and 8,256 unordered pairs. The substantive test is round-trip discrimination of the configurations, beyond the elementary orbit count.

_Finite evidence_ · [Cyclic Glucan Names PDF](cyclic-glucan-names.pdf) · [Glucan prefix scope](../papers/glucan-prefix-scope.md)

[Back to the guide](#how-to-read-this-map)

## Group G

**Graph actions and counting complexity**

When can a chemical skeleton implement an arbitrary symmetry or force a hard counting problem?

### G01 · Realizing every binary exchange space in carbon

For any binary matrix B with at least one row, a bridgeless degree-two-or-three carbon graph realizes exactly im B on individually fixed CH sites. After removing unused columns, size is linear in the number of output sites plus the number of nonzero entries. No isotope tags are needed.

_Written argument_ · [Composite Rings PDF](composite-rings-note.pdf) · [Moving Sites PDF](moving-sites-note.pdf)

### G02 · Which moving actions can be built?

A local subgroup and stabilizer test characterizes the specified global signed permutation actions on sites. The note gives sharing costs for odd abelian actions and bounds when heavy degree is three.

_Written argument_ · [Moving Sites PDF](moving-sites-note.pdf)

### G03 · Smallest trivalent S₆ action

With only CH readings, an effective S₆ requires at least 15 measured and 30 heavy vertices at maximum degree three. Equality forces the Tutte–Coxeter graph with one part measured. Compare the 30-site census of 746,708 orbits.

_Written argument + Finite evidence_ · [Moving Sites PDF](moving-sites-note.pdf)

### G04 · Odd index and amplification

The all-sign mirror invariant u is unchanged on passage to a subgroup of odd index. Block iteration produces bridgeless degree-three families with the two orders growing as 3ᵏ and 5ᵏ on 6ᵏ sites.

_Written argument_ · [Moving Sites PDF](moving-sites-note.pdf)

### G05 · A finite action inside an alkene library

Every action of a finite group on a finite nonempty set is represented on an invariant library of binary alkene relations on one connected graph under the specified labeling convention.

_Written argument_ · [Finite Actions PDF](finite-actions-note.pdf)

### G06 · Only maps matching occupied states are needed

For explicitly listed rational populations one can compute the separating order in polynomial time if transporters between occupied states can be enumerated in polynomial time using consistent names. A separate extremal formula gives the largest order and smallest attaining group for a multiplicity profile.

_Written argument_ · [Finite Actions PDF](finite-actions-note.pdf)

### G07 · Exact cover in the first detectable difference

Twin-path populations recover indexed exact-cover counts at a prescribed order. Even three sites per class and three classes per site give an NP-complete difference decision and #P-hard exact total variation under Turing reductions.

_Written argument + Finite evidence_ · [Twin Branches PDF](twin-branches-note.pdf)

### G08 · Covers from fixed, moving and linked sites

A scaled squared mirror difference on fixed sites counts covers. With all measured sites moving, covers correspond to rotation classes of products. Linked chairs give unique extensions after one reference is fixed.

_Written argument + Finite evidence_ · [Composite Rings PDF](composite-rings-note.pdf) · [Moving Sites PDF](moving-sites-note.pdf) · [Diamond PDF](diamond-note.pdf)

### G09 · The price of reversing local frames

At a fixed nonzero phase in the ternary route construction, the cost is 2d for even check size d and 2d + 6 for odd d, minimized over distinguishing checks. One fixed library changes its first difference from 12 to 16 when reversal permissions change.

_Written argument + Finite evidence_ · [Ternary Rings PDF](ternary-rings-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group M

**Distances, shapes and music**

What survives if the observer receives a histogram of pairs or triples and loses the indexing?

### M01 · Equal musical intervals

The two all-interval tetrachords 4-Z15 and 4-Z29 are an established example of homometry. The demonstration also uses a separate 24-position pair with all 253 triple counts equal.

_Finite evidence_ · [Music and rings](music-and-rings.md) · [Fiber PDF](fiber-note.pdf)

### M02 · Transporting deck ambiguity into three-dimensional geometry

On one backbone, equal indexed uppercase assignments and even identical three-atom shape inventories including hydrogens can coexist with distinct four-atom counts. Families exhibit increasing numbers of possibilities resolved at order four.

_Written argument + Finite evidence_ · [Fiber PDF](fiber-note.pdf) · [Music and rings](music-and-rings.md)

### M03 · Realizing every hand word on one backbone

For every even m ≥ 8 an unknotted 3m-carbon backbone supports all 2ᵐ indexed hand words in the template. This makes the abstract correlation examples comparable on the same ring.

_Written argument_ · [Fiber PDF](fiber-note.pdf) · [Orient PDF](orient-note.pdf)

### M04 · Preserving the full order of detection

The template transfers population comparisons to carbon shape counts at every order from two onward. Eight is sharp for recovery of a decoration for both distance and proper-motion shapes, even with the indexed uppercase data supplied.

_Written argument_ · [Orient PDF](orient-note.pdf)

### M05 · A cut polytope inside pair histograms

A face of the carbon pair-count polytope represents cut data with polynomial overhead. Separate zero-or-one distance constraints encode indexed exact cover.

_Written argument_ · [Orient PDF](orient-note.pdf)

### M06 · A population invisible to all triples

Two disjoint tetraene populations agree on every registered triple of 40 atoms. Four-carbon volume separates them. Pair-distance means leave a free combination recoverable by a fluctuation measurement.

_Written argument + Finite evidence_ · [Stereo Populations PDF](stereo-populations-note.pdf)

### M07 · Matching every donor marginal can lose the mixture

Two disjoint octahedral populations have identical trans fractions for all donor pairs. Joint observations on one configuration can separate them.

_Written argument + Finite evidence_ · [Coordination Observation PDF](coordination-observation-note.pdf)

### M08 · Registration across bridged metal centres

One atom map must carry every local reference frame modulo its template group. Bridge constraints can reject a match even if each metal separately admits it.

_Written argument + Finite evidence_ · [Common Frame Transport PDF](common-frame-transport-note.pdf) · [Coordination Observation PDF](coordination-observation-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group V

**Reconstruction, precision and choosing what to observe**

The experiment may be fixed in advance, depend on earlier answers or have to certify only one object.

### V01 · A noncycle with complete two-site projections

A second positive equation gives all 64 even seven-site words uniquely up to reversal. Every assignment of the four signs on any two sites extends. The first equation fails this at two pairs, proving inequivalence under switching and site permutation. The two positive-weight versions and a cycle have the same output table on three ideal 84-carbon drawings.

_Lean component + Finite evidence_ · [Columns PDF](columns-note.pdf) · [ContactSevenSecond](../../TetraStereo/Combinatorics/ContactSevenSecond.lean)

### V02 · Four witnesses, five adaptive questions, six fixed sites

For the union of signed A and positive B on fixed slots, a question reads both ordered signs at one site. The shortest certificates use three sites for 84 rows and four for 172. Choosing sites adaptively needs five in the worst case. A fixed list needs six. Knowing the model in advance takes four in the worst case.

_Finite evidence_ · [Columns PDF](columns-note.pdf) · [Probe placement](probe-placement.md)

### V03 · One flexible reading saves six

For two possible 32-site drawings, 16 fixed sites are necessary and sufficient. Nine fixed answers can choose the tenth reading to finish. A different drawing has a decisive eight-site window while another 21-site window fails.

_Written argument + Finite evidence_ · [Last PDF](last-note.pdf) · [Window PDF](window-note.pdf)

### V04 · Seeing fewer letters to recover more depth

Six E/Z readings and two comparisons distinguish all 161 normalized depth states of one eight-site drawing. Even a full eight-letter report can leave three. Eight binary questions are optimal by counting.

_Finite evidence_ · [Readings PDF](readings-note.pdf)

### V05 · An exact graph threshold for every viewing direction

For a generic placement of N ≥ d+2 points, recovery from every registered projection and specified distances is equivalent to (d+1)-vertex connectivity of the measurement graph. For a connected, noncomplete measurement graph of connectivity 1 ≤ κ ≤ d the exceptional axes have dimension d−κ.

_Lean component + Written argument_ · [View PDF](view-note.pdf)

### V06 · Two centroid distances handle all views

For a fixed connected placement, at most two carefully weighted centroid distances distinguish every compatible realization across viewing directions modulo depth shift and reflection. The sugar case separates fixed and view-dependent lists.

_Written argument + Finite evidence_ · [View PDF](view-note.pdf)

### V07 · Exactly which products of hands survive?

Under generic common-view comparison a product is invariant exactly when each sign block contributes evenly. Sequences of partial reflections realize independent block flips. Link topology gives exact distance counts for trees and cycles.

_Lean component + Written argument_ · [Atom PDF](atom-note.pdf)

### V08 · One chord can read a path of reflections

In a generic tree of pieces a distance reads the choices on the path between occurrence subtrees. At bounded diameter, one spiro-chain distance can have optimal minimum gaps of order 4⁻ᵐ for shapes and 2⁻ᵐ for relative junction words.

_Written argument + Finite evidence_ · [Atom PDF](atom-note.pdf)

### V09 · When adapting is worth paying for

Under the finite full-support and sufficiency assumptions, a state certificate insufficient globally characterizes possible strict expected savings for some positive prices. In an ordered 27-site chain four adaptive versus 14 fixed distances are sharp.

_Lean component + Written argument + Finite evidence_ · [Atom PDF](atom-note.pdf) · [Adaptive PDF](adaptive-note.pdf) · [Atom distances](atom-distances.md)

### V10 · Local contacts, global observability

In the pairwise binary constraint model the majority and affine-hull results characterize sufficient fixed observations and the parity equations shared by all survivors.

_Lean component_ · [ContactMajority](../../TetraStereo/Combinatorics/ContactMajority.lean) · [ContactHull](../../TetraStereo/Combinatorics/ContactHull.lean) · [Atom distances](atom-distances.md)

### V11 · Independent disorder and the support of a joint record

Two binary tethers realize triene parity. Three-state assemblies can realize a particular 16-word support impossible with binary groups in the stated model. The least word mass is at most 1/27 with at most three settings, versus uniform 1/16 with four.

_Written argument + Finite evidence_ · [Triene Observation Design PDF](triene-observation-design-note.pdf) · [Tetrahedral Tethers PDF](tetrahedral-tethers-note.pdf)

### V12 · Symmetry expands one written collection

For the symmetric five-site polyene, four indexed choices cover all 16 even words modulo allowed maps. A mark removes that expansion. For four sites one collection can give all odd words but at most six of the eight even words.

_Written argument + Finite evidence_ · [Polyene Symmetry Depth PDF](polyene-symmetry-depth-note.pdf) · [Common Realization PDF](common-realization-note.pdf)

### V13 · Records as sets of possible completions

Joint constraints on the same realization can disagree even when sitewise marginals agree. One five-ring example has 471 constraint records and 470 distinct completion sets over 3,131 tested assignments.

_Written argument + Finite evidence_ · [Shared Junctions PDF](shared-junctions-note.pdf) · [Common Realization PDF](common-realization-note.pdf) · [Registration and ring names](../papers/registration-and-ring-names.md)

### V14 · Two sites after seeing the report, all seven before

Each of two systems realizes each even lamp pattern in two opposite rows. Seeing the lamps first lets you choose two sites to recover the system and the entire signed row. If the locations must be fixed in advance, one explicit relative switch of the two equations forces all seven, even though the same lamp pattern is available for decoding. Each site has a witness pair agreeing everywhere else.

_Written argument + Finite evidence_ · [Probe placement](probe-placement.md) · [Columns PDF](columns-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group P

**Local shape, contacts and subdivision**

Changing which lengths, angles or clearances are fixed changes the theorem.

### P01 · Every allowable bend-sign pattern near a convex ring

At fixed edge lengths near any strictly convex planar polygon, the exact ternary patterns are all zero or at least four cyclic changes after deleting zeros. Zeros are maintained exactly. One may fix up to n−3 bond angles, or all diagonals of one triangulation.

_Written argument_ · [Puckering PDF](puckering-note.pdf)

### P02 · Mirror paths and a sharp count of signed measurements

For the parallel-arm systems the local minimum is b−1+min rᵢ. Nonplanar paths to the mirror exist exactly from two such measurements. On a five-site model an isotope removes the exchange making an intermediate achiral.

_Written argument + Finite evidence_ · [Puckering PDF](puckering-note.pdf)

### P03 · A sharp clearance transition on the diamond lattice

Above the stated H–H threshold, the rigid model permits one junction word and its complement and has polynomial recognition. With free methyls at strict clearance there are at most 12 terminal methyls and 16 words, both attained.

_Written argument + Finite evidence_ · [Diamond PDF](diamond-note.pdf)

### P04 · Eight sites can be jointly impossible

One staggered ring has 1,088 indexed placements and 254 of 256 words though every seven-site pattern works. The two exclusions survive free methyl rotation. In a separate six-ring model, the flexible branch at p = 40/27 supplies the positive witnesses for a not-all-equal relation at 212–216 pm. Chairs at p = 2 enter the exclusion argument.

_Written argument + Finite evidence_ · [Diamond PDF](diamond-note.pdf) · [Flex PDF](flex-note.pdf)

### P05 · Minimum backbones as a covering problem

For H from 188.8 to 200.5 pm in the specified flexible model one backbone carries at most 192 words, and two suffice for all 256. For separated pairs at the narrower interval the first six cover numbers are 2, 3, 4, 7, 10 and 15.

_Written argument + Finite evidence_ · [Flex PDF](flex-note.pdf)

### P06 · Subdivision with prescribed local hands and spatial type

At the lattice threshold every sufficiently large even uniform length works for graphs of maximum degree four. With flexible torsion and the note’s clearance hypotheses, arbitrary sufficiently large independent lengths preserve any given tame embedding and prescribed junction signs.

_Written argument_ · [Diamond PDF](diamond-note.pdf) · [Flex PDF](flex-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group T

**Straight-edge motion and embedded graphs**

Here motion means continuous paths of embeddings with straight edges, variable lengths and angles and only the indicated local restrictions.

### T01 · Specify the allowed space before asking about completeness

Configurations are path components modulo one allowed relabeling. With effective semialgebraic data, one can ask whether an encoding merges or splits classes. Lean proves the reduction to connectivity and transport under stated assumptions.

_Lean component + Written argument_ · [ConfigurationSpaceCells](../../TetraStereo/Combinatorics/ConfigurationSpaceCells.lean) · [Registration and ring names](../papers/registration-and-ring-names.md) · [Proof status](../../RING_STATUS.md#testing-an-encoding-against-allowed-motions)

### T02 · All six-vertex simple graphs

Spatial-graph homology plus the ordered polygon type of every six-cycle suffices for labelled straight-edge motion. The replay covers 156 graph types × 3,120 order types. Classical invariants are inputs to this sufficiency statement.

_Written argument + Finite evidence_ · [Six vertex subgraphs](../papers/six-vertex-subgraphs.md) · [Six vertex ring motion](../papers/six-vertex-ring-motion.md) · [Six vertex motion census](../papers/six-vertex-motion-census.md)

### T03 · The disputed count of 28

K₅ with one vertex added adjacent to two clique vertices has 28 labelled motion components by the proposed certificate with 3,092 motions. Both journal versions report a lower bound of 30. A transcription of a dissertation abstract also lists 28 next to (12,3). The [comparison](novelty/reviews/T.md#t03) explains what remains to check against the original figures.

_Written argument + Finite evidence_ · [Six vertex 28 certificate](../papers/six-vertex-28-certificate.md)

### T04 · Hand without knots or disjoint rings

In a subdivided edge of K₅ the specified mirror pair has unknotted cycles and no disjoint cycles. Two colours never distinguish it among 24 patterns, while three work for 9 of 180. The criterion specifies which sites differ.

_Written argument + Finite evidence_ · [Six vertex cage colours](../papers/six-vertex-cage-colours.md)

### T05 · Removing side trees from a motion test

Retain the full allowable atom correspondences. At four retained bonds keep the full tetrahedral constraint, at three keep one signed volume, and at two the hand can be restored along a suitable core path. Adjacent centres and branched trees are included.

_Lean component + Written argument_ · [Tetrahedral ring core](../papers/tetrahedral-ring-core.md) · [Straight bond ring configurations](../papers/straight-bond-ring-configurations.md)

### T06 · What a short unicyclic name must retain

With the side-tree reduction one polygon decides the motion. The 3–7 edge classifier transports ordered knot, curl and traversal data under the permitted correspondence. A reversed heptagon and its mirror illustrate why the action matters.

_Written argument + Finite evidence_ · [Short ring motion names](../papers/short-ring-motion-names.md) · [Heptagon motion](../papers/heptagon-motion.md)

### T07 · A diether with 36 classes, 46 including mirrors

For the 48 deposited structures, 30 certified motions with all 210 bonds straight close the gap between separation bounds and equivalences. Reflections give six self-mirror classes and twenty pairs. A 20-element group detects end exchange.

_Written argument + Finite evidence_ · [Straight bond ring configurations](../papers/straight-bond-ring-configurations.md) · [Diether affine meridians](../papers/diether-affine-meridians.md) · [Saturated diether end exchange](../papers/saturated-diether-end-exchange.md) · [Saturated diether topology](../papers/saturated-diether-topology.md) · [Ring motion replays](../papers/ring-motion-replays.md)

### T08 · Two poles and an extra invariant

Parallel two-bond paths between two unconstrained poles have connected labelled motion space, with or without the direct edge. Two strict bridgeheads can introduce a third invariant already on bicyclo[1.1.1]pentane.

_Written argument + Finite evidence_ · [Two pole ring motion](../papers/two-pole-ring-motion.md) · [Marked bicyclopentane](../papers/marked-bicyclopentane.md)

### T09 · Motion of K₃,ₙ from pairs and triples

With apices off the base plane, record sides, majority comparisons and the dissenting coordinate on each edge of directed triangles. These decide the component. Permitting plane crossings leads to an oriented circular sequence of components with crossing restrictions.

_Written argument_ · [Three pole majority theory](../papers/three-pole-majority-theory.md) · [Three pole base crossings](../papers/three-pole-base-crossings.md) · [Three pole molecular examples](../papers/three-pole-molecular-examples.md)

### T10 · A shared tetrahedron yields linear inequalities

For K₄,ₙ with all apices strictly inside one common tetrahedron, a gap among barycentric ratios classifies pair contacts. Log coordinates turn the component test into strict linear inequalities. Three apices give 276 labelled components and five classes after exchanges.

_Written argument + Finite evidence_ · [Common tetrahedron ring motion](../papers/common-tetrahedron-ring-motion.md)

### T11 · Strict interiors at all seven sites

The strict K₄,₃ carbon model with four pendant hydrogens has 1,248 labelled components, reducing to twelve classes in six mirror pairs. Every class is chiral under those rules.

_Written argument + Finite evidence_ · [Strict seven site cage](../papers/strict-seven-site-cage.md)

### T12 · Testing straight chords along conformal motion

For the specified conformal family a quadratic equation locates candidate crossings of initially noncoplanar quadruples. A second test filters actual segment contacts. Related determinants detect changes of local hand.

_Written argument_ · [Conformal straight bond motion](../papers/conformal-straight-bond-motion.md)

### T13 · Boundary routing and simultaneous graphs

Disjoint boundary paths give the strict tetrahedral feasibility test. For piecewise-linear embeddings the local and spatial comparisons must use the same graph map.

_Written argument_ · [Tetrahedral boundary routing](../papers/tetrahedral-boundary-routing.md) · [Spatial graph recognition](../papers/spatial-graph-recognition.md)

[Back to the guide](#how-to-read-this-map)

## Group L

**Linked rings and alkene circuits**

The topology can survive even when local letters, and sometimes other invariants, agree.

### L01 · Unbounded multiplicity at fixed E or Z

For each M ≥ 0 a labelled constitution with 12M+10 carbons per ring has at least 2M+1 polygonal embeddings at each fixed letter. One C₆₄ skeleton has at least 49 per letter. A Whitehead example uses more than linking number.

_Lean component + Written argument + Finite evidence_ · [Alkene whitehead stereochemistry](../papers/alkene-whitehead-stereochemistry.md) · [Alkene oriented ring linking](../papers/alkene-oriented-ring-linking.md)

### L02 · Beyond Jones and Conway

For each m positive at least m+1 embeddings on one specified labelled graph agree on the alkene letter, signed linking number, oriented Jones and Conway polynomials, including the individual ring polynomials.

_Written argument_ · [Mutant ring polynomials](../papers/mutant-ring-polynomials.md)

### L03 · Higher linking and the carrier of a thread

Borromean and four-ring Brunnian examples can require all components. A related model distinguishes which local centre carries a thread when local assignments match. Explicit isotopies test which labels obstruct mirror exchange.

_Written argument + Finite evidence_ · [Borromean alkene configurations](../papers/borromean-alkene-configurations.md) · [Brunnian alkene chains](../papers/brunnian-alkene-chains.md) · [Correlated ring stereochemistry](../papers/correlated-ring-stereochemistry.md) · [Linked ring mirror isotopies](../papers/linked-ring-mirror-isotopies.md)

### L04 · A signal need not track the topological hand

Linked-ring computations give opposite circular-dichroism signals without changing the indicated hand. Relaxed conformers are a control. This concerns a proposed observable, not an invariant theorem.

_Finite evidence_ · [Alkene link ecd](../papers/alkene-link-ecd.md) · [Alkene link ecd minima](../papers/alkene-link-ecd-minima.md)

### L05 · One shared parity for any circuit length

Two equivalent chains between successive alkenes give exactly two switching classes. Forgetting a single frame permits both. Isotope reading needs corrections if priority changes along a chain.

_Lean component + Written argument + Finite evidence_ · [Alkene circuit parity](../papers/alkene-circuit-parity.md) · [Betweenanene bridge stereochemistry](../papers/betweenanene-bridge-stereochemistry.md)

### L06 · Paired networks with fixed endpoints

For connected paired networks use cycle signs and paths between anchors. The theta cage has four outcomes with fixed hands and 40 allowing all hands. Two suitable isotope marks make all three spoke readings accessible.

_Lean component + Written argument + Finite evidence_ · [Alkene network switching](../papers/alkene-network-switching.md)

### L07 · When two partial records forbid one another

Two theta-cage observations each permit 20 of the 40 configurations with empty intersection. Ordinary conversion can merge them. The repair preserved all 621 tested observations using the original identifier.

_Lean component + Finite evidence_ · [Partial ring stereochemistry](../papers/partial-ring-stereochemistry.md)

### L08 · Exact hydrogen cost of directional SMILES

In the alternating CH and two-coordinate N model, even cis count needs no explicit H. Odd needs exactly two on a CH–CH single bond. Without a suitable bond the requested directional pattern is impossible.

_Lean component + Written argument_ · [Cyclic directional smiles](../papers/cyclic-directional-smiles.md)

[Back to the guide](#how-to-read-this-map)

## Group I

**Inverse problems for ring descriptors**

Assume the named reader, constitution and indexing. Which assignments can be recovered from its output?

### I01 · A constitutional tie is a reflection

In the admitted saturated ring model, two directions tie exactly when the decorated cycle admits the relevant focus-fixing reflection. Local orientation then depends on transported pendant and donor ranks.

_Written argument_ · [Unicyclic constitutional priority](../papers/unicyclic-constitutional-priority.md) · [Substituted ring priority](../papers/substituted-ring-priority.md) · [Branched cycloalkane stereo](../papers/branched-cycloalkane-stereo.md)

### I02 · The exact threshold for a collision

For the eight specified simple substituents, some inequivalent assignments have identical indexed output exactly when at least eight sites are active and at least two distinct constitutional reflections fix active sites. Uniform halogen collisions start at eight and persist at every larger size.

_Written argument_ · [Sparse ring inverse](../papers/sparse-ring-inverse.md) · [Every size uniform collision](../papers/every-size-uniform-collision.md) · [Subdivided ring inverse](../papers/subdivided-ring-inverse.md) · [Complete ring descriptor collisions](../papers/complete-ring-descriptor-collisions.md)

### I03 · What survives branching?

Primitive cyclic colour words give recovery up to symmetry. The converse direction of the sparse result fails for general pendant trees. A nine-axis example still has full recovery. Uniform branched rings have only quadratically many inverse-map types.

_Written argument + Finite evidence_ · [Primitive ring recovery](../papers/primitive-ring-recovery.md) · [Branched axis transfer](../papers/branched-axis-transfer.md) · [Uniform branch rank window](../papers/uniform-branch-rank-window.md)

### I04 · An inverse by disjoint binary linear systems

For the admitted saturated C/O/S monocycle reader, an indexed complete output splits into disjoint affine solution sets. The heterocycle study recovers the five aldohexopyranose hands. Partial inputs require retaining joint conditions.

_Written argument + Finite evidence_ · [Ring affine inverse](../papers/ring-affine-inverse.md) · [Heterocycle ring recovery](../papers/heterocycle-ring-recovery.md) · [Partial branched ring stereo](../papers/partial-branched-ring-stereo.md)

### I05 · Lowercase exactly detects achirality on odd active counts

In this C/O/S domain with A odd and at least three, achirality is equivalent to a lowercase entry. Its count equals the rotation stabilizer order for achiral configurations. A reflection of the constitution gives exactly 2^((A−1)/2) achiral classes, otherwise none.

_Written argument_ · [Odd ring chirality](../papers/odd-ring-chirality.md)

### I06 · One auxiliary bit per site leaves at most sixteen words

With at least five active sites each fixed by some constitutional reflection, every attainable second-donor trace has 2ᵏ indexed preimages, where k is one plus one for even size plus two for divisibility by three. With the complete letters it gives recovery for size coprime to six.

_Written argument_ · [Ring second donor trace](../papers/ring-second-donor-trace.md)

### I07 · Recovering what final letters omit

One focus and a complete occurrence arm recover an admitted monocycle. Two suitable carbon roots recover tagged hands under outward-tree conditions. A bicyclic study identifies the paths that carry the missing observations.

_Written argument + Finite evidence_ · [One arm ring certificate](../papers/one-arm-ring-certificate.md) · [Two root ring recovery](../papers/two-root-ring-recovery.md) · [Multiple cycle occurrences](../papers/multiple-cycle-occurrences.md)

### I08 · How many extra relative readings suffice?

One absolute orientation plus a connected set of face relations can recover a configuration. Some uniform octagon outputs need two extra relations. A 48-site output permits 1,287 configurations requiring eleven observations. A weight-constrained 210-case family needs eight.

_Written argument + Finite evidence_ · [Ring configuration recovery](../papers/ring-configuration-recovery.md) · [Minimum octagon face observations](../papers/minimum-octagon-face-observations.md) · [Exact 48 ring descriptor inverse](../papers/exact-48-ring-descriptor-inverse.md) · [Weight constrained ring observations](../papers/weight-constrained-ring-observations.md)

### I09 · Chirality and remote bits can disappear

Complete uppercase sequences can span achiral and chiral configurations. A fixed 16-carbon ring can lose arbitrarily many pendant bits as the side chains grow. In a two-ring family the central alkene retains a twofold donor ambiguity.

_Written argument + Finite evidence_ · [Chirality from ring descriptors](../papers/chirality-from-ring-descriptors.md) · [Stereogenic pendant ring inverse](../papers/stereogenic-pendant-ring-inverse.md) · [Two ring alkene inverse](../papers/two-ring-alkene-inverse.md)

### I10 · Pairwise feasibility and fixed local hand both mislead

Every pair of three specified fluorocyclobutane requirements can occur while all three cannot. A fixed pentachlorocyclopentane hand can give R, S, r, s or no descriptor as other hands change.

_Written argument + Finite evidence_ · [Joint branched ring stereo](../papers/joint-branched-ring-stereo.md) · [Five descriptors at one ring carbon](../papers/five-descriptors-at-one-ring-carbon.md)

### I11 · Reading an alkene word with a tetrahedral probe

For the repeating polyene model the two directions at a halogen probe differ under Rule 3 precisely when the two directional geometry words differ. The mixed-site reader orders arms with multiple stereochemical rules on one cycle.

_Written argument + Finite evidence_ · [Ring alkene geometry words](../papers/ring-alkene-geometry-words.md) · [Mixed rule ring order](../papers/mixed-rule-ring-order.md)

[Back to the guide](#how-to-read-this-map)

## Group H

**Chemical graph comparisons and formal algorithms**

These are mathematical claims about specified rules, graphs and programs. They do not establish universal IUPAC correctness.

### H01 · An isotope selects a pairing by an interval

In the four-arc cage family a label t bonds along a long arc of length u selects its endpoints exactly when abs(2t−u) < v for short length v. Equality selects the short pairing. Odd u and v=1 need two labels for the long pairing.

_Lean component + Written argument + Finite evidence_ · [Crosslinked alkene equal arrivals](../papers/crosslinked-alkene-equal-arrivals.md) · [Crosslinked alkene single isotope](../papers/crosslinked-alkene-single-isotope.md) · [Shared isotope paths](../papers/shared-isotope-paths.md)

### H02 · Isotopic geometry when both ends tie

Balanced cages can turn an enantiomer pair into diastereomers while both ends tie. The betweenanene extension identifies which isotope patterns change the readout on a fixed bridge arrangement.

_Written argument + Finite evidence_ · [Balanced cage isotope pairing](../papers/balanced-cage-isotope-pairing.md) · [Betweenanene isotope patterns](../papers/betweenanene-isotope-patterns.md)

### H03 · Prism and cage priority algorithms

Two isotope words determine every site on ideal outward-H prisms in linear time. Joint carbon and hydrogen rankings can reverse one descriptor. Dodecahedrane tests the role of a shared map across paths.

_Written argument + Finite evidence_ · [Isotope Cage PDF](isotope-cage-note.pdf) · [Joint Isotope PDF](joint-isotope-note.pdf) · [Prism Mass PDF](prism-mass-note.pdf)

### H04 · Early isotope decisions require remote context

A sphere-two mass comparison can require unbounded constitutional lookahead. One methyl or methylene change can switch distant outputs or the entire ring’s assignments. A remote branch can select the donor that matters.

_Written argument + Finite evidence_ · [Isotope parent horizon](../papers/isotope-parent-horizon.md) · [Antipodal pendant crossover](../papers/antipodal-pendant-crossover.md) · [Halocycloalkane priority](../papers/halocycloalkane-priority.md) · [Addressed ring donors](../papers/addressed-ring-donors.md)

### H05 · A cycle in priority is a tournament problem

Four-way ranking with strict antisymmetric but nontransitive comparisons makes output depend on ordering. A fixed tetrahedron gives a 12-to-12 split across 24 equivalent serializations under the specified labeller.

_Lean component + Finite evidence_ · [Isotope Priority PDF](isotope-priority-note.pdf) · [TetrahedralPriorityTournament](../../TetraStereo/Combinatorics/TetrahedralPriorityTournament.lean)

### H06 · Equivariance as a test of assignment

Symmetry-related alkene sites can receive different letters after canonical round trips. Five independently adjustable constitutional controls generate all 32 output words while retaining the designated geometries.

_Lean component + Written argument + Finite evidence_ · [Alkene Orbit PDF](alkene-orbit-note.pdf) · [Programmable Ring Priorities PDF](programmable-ring-priorities-note.pdf) · [EquivariantWinners](../../TetraStereo/Combinatorics/EquivariantWinners.lean)

### H07 · Fresh roots, repeated returns and transfer

Rebuilding both comparisons can change either or both priorities. The saturated transfer transports the two fresh comparisons. Additional cycle conditions delimit a polycyclic extension. Duplicate origins alone can separate polycyclic ligands.

_Lean component + Written argument_ · [First Return Correction PDF](first-return-correction-note.pdf) · [Alkene end root sources](../papers/alkene-end-root-sources.md) · [Alkene tetrahedral transfer](../papers/alkene-tetrahedral-transfer.md) · [Double ended alkene return](../papers/double-ended-alkene-return.md) · [Polycyclic alkene transfer](../papers/polycyclic-alkene-transfer.md) · [Polycyclic alkene rule1b](../papers/polycyclic-alkene-rule1b.md) · [Octylcyclooctene root assignment](../papers/octylcyclooctene-root-assignment.md)

### H08 · When a fork overturns a priority

Constitutionally ordered children with identical auxiliary labels can give opposite results. Parent ranks and order inheritance matter even with three children in two Rule 4a classes or no isotope mark.

_Lean component + Written argument + Finite evidence_ · [Tied Child Rule4A PDF](tied-child-rule4a-note.pdf) · [Three Child Rule4A PDF](three-child-rule4a-note.pdf) · [Unmarked Fork PDF](unmarked-fork-note.pdf) · [Late Isotope PDF](late-isotope-note.pdf) · [EndpointRankSeparation](../../TetraStereo/Combinatorics/EndpointRankSeparation.lean)

### H09 · Activation inside nested branches

Inverting one hand can activate a chain of comparisons. Higher forks separate rooted mirror symmetry from descriptor case. Twin chains and stereogenic pendants give distinct realizations of these mechanisms.

_Written argument + Finite evidence_ · [Nested fork activation](../papers/nested-fork-activation.md) · [Fork class priority](../papers/fork-class-priority.md) · [Twin fork order](../papers/twin-fork-order.md) · [Stereogenic side chain priority](../papers/stereogenic-side-chain-priority.md) · [SingleLeafForkActivation](../../TetraStereo/Combinatorics/SingleLeafForkActivation.lean)

### H10 · Kekulé independence and copy identity

On admitted perfectly matched components, feasible-partner means make the prepared graph invariant to allowed changes of drawing. A separate theorem characterizes recovery of copy flags from ancestor labels and gives an unbounded obstruction.

_Lean component_ · [Proof status](../../RING_STATUS.md#constitutional-priorities-across-alternative-ring-drawings)

### H11 · When does the priority policy matter?

Valence recovers real versus duplicate status on a specified domain. For retained trees an exact decision tree lists shared-policy outcomes, and a finite extension test characterizes global transitivity on two infinite distance orders.

_Lean component_ · [Proof status](../../RING_STATUS.md#which-ambiguity-can-affect-a-constitutional-result)

### H12 · Path reversal and arbitrary-order interactions

A bridge characterizes unique neighboring occurrences under path reversal. In a separate cumulene family the descriptor changes exactly on suppressing every interior duplicate pair. A Boolean expansion reconstructs the result at all orders.

_Lean component_ · [Proof status](../../RING_STATUS.md#coupled-oxime-readings-and-reconstructed-roots) · [Proof status](../../RING_STATUS.md#cumulene-interactions-at-every-positive-order)

### H13 · From eligible promotions to report membership

Pairing parity gives exact two-pair casing and consensus in the specified regenerated evaluator. Other results give cancellation for immediate-slot-only changes and localize policy disagreements. Strict constitutional roots ignore auxiliary differences.

_Lean component_ · [Proof status](../../RING_STATUS.md#established-connections) · [Proof status](../../RING_STATUS.md#full-path-graph-derivation-and-recursive-report)

### H14 · Witnesses against representation independence

Atom numbering, bond order in an input file, stereocentre perception and auxiliary policies can change program results. The propellane and fluorospiro studies provide controls. A disagreement at a remote occurrence alone need not change a final letter.

_Lean component + Finite evidence_ · [Propellane bridgehead geometry](../papers/propellane-bridgehead-geometry.md) · [Proof status](../../RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question) · [Proof status](../../RING_STATUS.md#verification-boundary)

### H15 · Canonical records for positive tests

For positive conjunctions of a finite test menu, retain the inclusion-maximal accepted test sets in each descriptor fibre. A query must be witnessed by a single realization. Translation-invariant observation problems also admit a no-adaptive-gain criterion.

_Lean component_ · [PositiveConjunctionProfiles](../../TetraStereo/Combinatorics/PositiveConjunctionProfiles.lean) · [AdaptiveOrbit](../../TetraStereo/Combinatorics/AdaptiveOrbit.lean) · [Common Realization PDF](common-realization-note.pdf)

### H16 · Root deletion and recovering component multiplicities

A simple-path occurrence tree retains ancestor-return flags. Deleting its root decomposes the entries, and the inverse counting law recovers component multiplicities under the classification hypotheses.

_Lean component_ · [RootDeletionDeck](../../TetraStereo/Combinatorics/RootDeletionDeck.lean)

### H17 · The remaining chemical question

No single argument here proves every admitted ring receives the intended IUPAC assignment. Source interpretation, recursive priorities, observation domains and the meaning of permitted motion remain distinct obligations.

_Written argument_ · [Proof status](../../RING_STATUS.md#domain-and-remaining-work) · [Proof status](../../RING_STATUS.md#verification-boundary)

[Back to the guide](#how-to-read-this-map)

## Group E

**From a molecular input to a complete report**

Where can the same printed letter hide a different derivation? These are formal results about the stated procedures.

### E01 · An acyclic whole-report specification

For finite single-bond acyclic requests meeting the formal domain conditions, the actual centre inventory has no duplicates. Every detected centre has the specified final outcome including allowed failures of strict ranking. The specification uses the evaluator’s intermediate auxiliary descriptors.

_Lean component_ · [LocalizedOrderedPhysicalMoleculeDomain](../../TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeDomain.lean) · [LocalizedOrderedPhysicalMoleculeCorrectness](../../TetraStereo/OneCenter/LocalizedOrderedPhysicalMoleculeCorrectness.lean)

### E02 · All-ligand duplicate-mass cancellation

Rebuilding priorities with zero mass at ring duplicates preserves the three-way result on every admitted pair of directions. A tie is also preserved. This leaves the separate distance observer untouched.

_Lean component_ · [RingZeroDuplicateMass](../../TetraStereo/Engine/RingZeroDuplicateMass.lean) · [RingZeroMassReport](../../TetraStereo/Engine/RingZeroMassReport.lean) · [Proof status](../../RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question)

### E03 · When promotion can be skipped

A simple path between root neighbours avoiding the root yields returning occurrences. At the original root, fewer than three origin-zero duplicates suffice to avoid promotion in the grouped procedure. An unresolved tie then gives a refusal.

_Lean component_ · [RingRootReturnPath](../../TetraStereo/Engine/RingRootReturnPath.lean) · [RingRootReturn](../../TetraStereo/Engine/RingRootReturn.lean) · [RingPromotionCut](../../TetraStereo/Engine/RingPromotionCut.lean)

### E04 · Canonical words across equally ranked occurrences

Sorting a full sphere by entire path keys gives the same reference word under every legal ordering of equal keys, including across parents. A recursive derivation of the full-path report is independent of invoking the publication table.

_Lean component_ · [RingFullPathReport](../../TetraStereo/Engine/RingFullPathReport.lean) · [Proof status](../../RING_STATUS.md#full-path-graph-derivation-and-recursive-report)

### E05 · Replacing ordered paths by signed inventories

For applicable tied pairs in the public recursive store, reference populations agree with the four-list contest. Ordinary ties admit an unordered path-inventory characterization, and a separate evaluator reconstructs the whole report.

_Lean component_ · [RingPopulationReport](../../TetraStereo/Engine/RingPopulationReport.lean) · [RingStereoInventoryReport](../../TetraStereo/Engine/RingStereoInventoryReport.lean)

### E06 · A parent-by-parent traversal can change an assignment

In the 41-atom case the same eight frozen auxiliaries produce an R/S outcome by grouped traversal and refusal by full-path traversal. A separate 48-atom comparison opposes a whole-population 5-to-4 vote to a per-parent majority.

_Lean component + Finite evidence_ · [Proof status](../../RING_STATUS.md#full-path-graph-derivation-and-recursive-report) · [RingPopulationReport](../../TetraStereo/Engine/RingPopulationReport.lean)

### E07 · Consensus over uncertain hydrogen placements

Under the public model every placement must be admitted and yield the same requested report. One agreed refusal remains a successful row. Incompatible reports fail the outer request. The domain theorem also covers order and repetition of requested sites.

_Lean component_ · [RingHydrogenReport](../../TetraStereo/Engine/RingHydrogenReport.lean) · [RingHydrogenReportDomain](../../TetraStereo/Engine/RingHydrogenReportDomain.lean)

### E08 · Bond-record permutation invariance

The public raw result is invariant under reordering bonds, through implicit hydrogen preparation and independent pyramidal placements. This is one precise input transformation. It does not settle arbitrary atom renumbering in other programs.

_Lean component_ · [RingBondImplicitReport](../../TetraStereo/Engine/RingBondImplicitReport.lean) · [Proof status](../../RING_STATUS.md#runtime-and-coordinate-controls)

### E09 · Metric independence from graph order

If removing one edge leaves a forest, the stated origin metrics agree on stores and reports under the domain assumptions. A stronger sufficient test uses the ordering of actual closure origins at eligible occurrences.

_Lean component_ · [RingOriginOrderGraph](../../TetraStereo/Engine/RingOriginOrderGraph.lean) · [RingOriginMetricReport](../../TetraStereo/Engine/RingOriginMetricReport.lean)

### E10 · A single change can witness disagreement

A raw report difference implies a pivotal occurrence with identical incoming stores. A strict constitutional root is insulated. A 13-atom example isolates exactly two relevant occurrences among twelve, across all 4,096 policies.

_Lean component + Finite evidence_ · [RingOriginCausal](../../TetraStereo/Engine/RingOriginCausal.lean) · [RingOriginTwinStore](../../TetraStereo/Engine/RingOriginTwinStore.lean) · [Proof status](../../RING_STATUS.md#repaired-chemical-controls-and-remaining-rule-1b-question)

### E11 · Casing can depend on numbering

A neutral fluorospiro example switches uppercase S to lowercase s under renumbering in the pinned release. Reflection takes the corresponding cases to R and r. The independent calculation keeps the spatial hand classification consistent.

_Lean component + Finite evidence_ · [CentresRingSpiroCasing](../../TetraStereo/Examples/CentresRingSpiroCasing.lean) · [RingSourceComparisonAgreement](../../TetraStereo/Examples/RingSourceComparisonAgreement.lean) · [Proof status](../../RING_STATUS.md#runtime-and-coordinate-controls)

### E12 · Tracing disagreement to a regenerated auxiliary

Comparing the matched frozen and regenerated procedures yields a necessary downstream witness for disagreement. This concerns the named algorithms and preserves the separation between source equations and chemical approval.

_Lean component_ · [LocalizedChemicalRingExactCertificate](../../TetraStereo/Engine/LocalizedChemicalRingExactCertificate.lean) · [LocalizedChemicalRingFrozenExecution](../../TetraStereo/Engine/LocalizedChemicalRingFrozenExecution.lean) · [Proof status](../../RING_STATUS.md#established-connections)

[Back to the guide](#how-to-read-this-map)

## Group J

**What survives a join?**

A site compares two signs. A join matches a pair of shared signs and then removes them. When does every integer point in the real span of the remaining signs have even sum? The first four results also allow unobserved arms.

### J01 · One distinguished element decides parity

On a finite tree with antipodal, even-width tables of constant product exhibiting both readings at each shared pair, suppose every vertex passes. Sum the vertex equation lattices on the shared coordinates to obtain K. Half the sum of the restrictions of any local all-odd equations defines a class θ in the torsion of the quotient by K. It vanishes exactly when parity survives. Otherwise the least depth is one plus the number of times θ can be divided by two in this group.

_Written argument + Finite evidence_ · [Join PDF](join-note.pdf) · [Proof status](../../RING_STATUS.md#when-every-piece-passes)

### J02 · The same 512 words and group, opposite parity

Two ten-pair readouts with hidden arms give the same 512 words up to reversal, with real rank 62, binary rank 61 and a cyclic quotient of order 16. In the group of equation restrictions θ is 0 or 8. One observed pair changes signs without changing its reading. A parity failure adds no sign solution.

_Finite evidence_ · [Join PDF](join-note.pdf) · [Proof status](../../RING_STATUS.md#when-every-piece-passes)

### J03 · Failure can require the entire tree

For any finite tree with an edge and any positive depth h, one can keep all proper connected subtrees passing while the whole tree first fails at denominator 2ʰ. Exposed markers count as exterior. A bit at each vertex changes one pair without changing a reading. The sum of these bits modulo two is the parity on a generator. The model has hidden arms.

_Written argument + Finite evidence_ · [Join PDF](join-note.pdf)

### J04 · Slope precision on one edge

For two locally passing sides, compatibility is intersection of their allowed slope sets. If they miss, the power of two dividing the slope difference gives the exact two-adic denominator exponent of both shared coordinates for every rational lift of every odd point.

_Written argument + Finite evidence_ · [Join PDF](join-note.pdf)

### J05 · A forced zero on two marked arms

In a fully observed unique realization at binary excess three, if the binary span of differences contains reversal of both marked arms alone, the real span contains a vector zero there and equal to ±1 on every other arm. Two such sides cannot form a genuine parity cut.

_Written argument_ · [Join PDF](join-note.pdf) · [Algebra PDF](algebra-note.pdf)

### J06 · When a join cannot create a rank gap

For a fully observed genuine parity cut with parent excess at most four, if both children have equal real and binary ranks, so does the parent. At excess four a reduced split with at least two sites on each side has child excesses two and two. All-odd equations on disjoint blocks give a separate closure criterion at any excess.

_Written argument_ · [Join PDF](join-note.pdf) · [Two Bit PDF](two-bit-note.pdf)

### J07 · Thirteen sites for a nontrivial reduced split

After suppressing freely reversible shared pairs in the fully observed model, a parity cut with at least two sites on each side needs at least thirteen sites. The bound uses the seven-site classification. The bound of sixteen requires a seven-site noncycle and a partner of excess four with the marked reversal in its binary span. Attainment at thirteen is open.

_Written argument + Finite evidence_ · [Join PDF](join-note.pdf) · [Seven PDF](seven-note.pdf)

### J08 · Can a genuine cut have nonzero θ under full coverage?

Every arm must belong to an observed pair. A common homogeneous real system must give every even word exactly once up to reversal and no odd word. Can a genuine cut with locally passing children lose integer parity? Irreducible systems require a separate test.

_Written argument_ · [Join PDF](join-note.pdf) · [Two Bit PDF](two-bit-note.pdf) · [Mixed PDF](mixed-note.pdf)

### J09 · Reading the cut from two bits of information

In a fully observed unique model a uniform oriented signing gives at least two bits of mutual information across every proper nonempty cut. Equality means that the readings on each side determine that side’s signs up to reversal. The mutual information equals the entropy of the signed scalar contribution. Changing just two readings at a time detects all equality cuts.

_Written argument + Finite evidence_ · [Two Bit PDF](two-bit-note.pdf) · [Mixed PDF](mixed-note.pdf)

### J10 · The third pairing of four corners

For two crossing equality cuts all four corners are equality cuts. The third pairing has exactly four bits of mutual information. The cactus representation uses the theorem of Dinitz and Nutov. At excess two or three the cuts are intervals on paths of free links.

_Written argument_ · [Two Bit PDF](two-bit-note.pdf)

### J11 · Canonical tree from a sign table

For at least three sites the strong parity cuts determine a tree whose internal tables are signed cycles or irreducible systems. Matching two signs per edge recovers exactly the full table. Three wirings of the same fourteen-site factors give 18, 14 and 14 equality cuts.

_Written argument + Finite evidence_ · [Two Bit PDF](two-bit-note.pdf) · [Mixed PDF](mixed-note.pdf)

### J12 · Sharp cut count away from cycles

For n sites a cycle has n(n−1)/2 unordered parity cuts. Every noncycle has at most (n−5)(n−6)/2 + 6. Equality expands one site of a seven-site noncycle to a path with freely shared signs. The argument uses the classification through six.

_Written argument_ · [Two Bit PDF](two-bit-note.pdf) · [Seven PDF](seven-note.pdf) · [Unique PDF](unique-note.pdf)

### J13 · Independent replacement inside six rows

When six pinned indicators sum to zero over the binary field but their sum is nonzero modulo twice the solution lattice, any partition into three pairs admits independent replacements preserving the three binary differences. Each cell sees all four relative patterns. Lean checks the local exchange and pattern statements.

_Lean component + Written argument_ · [Paired PDF](paired-note.pdf) · [ContactSextetMatch](../../TetraStereo/Combinatorics/ContactSextetMatch.lean)

### J14 · How often a six-row failure must recur

On M = 2ᵐ inputs with m ≥ 4, a three-bit graph and a character bit satisfying the four-row identity have at least M/2 − 4 failures if they have any. The equality pattern is classified. At excess three a rank gap in a unique direct realization forces at least M − 14 failures for each nonaffine lattice character of the specified kind.

_Written argument + Finite evidence_ · [Paired PDF](paired-note.pdf)

### J15 · A first dependence of arbitrary power-of-two size

For k = 2ᵖ with p ≥ 3 a sign system on k(k−1)/2 + 2p + 6 arms has k sign rows up to reversal and one realization per even word on p+1 observed pairs. Its first nonempty affine dependence of pinned indicators needs all k rows. It has an odd integer point.

_Written argument_ · [Paired PDF](paired-note.pdf)

### J16 · A product with an invisible direction must escape

At binary excess three every failing sextet requires a componentwise product involving a reading-preserving direction outside the binary span of differences. The factors are restricted as in the mixed-product theorem. The calculation uses 492 marked graph types and 108 after forgetting the mark.

_Written argument + Finite evidence_ · [Mixed PDF](mixed-note.pdf) · [Paired PDF](paired-note.pdf)

### J17 · Local affinity versus global affinity

Under closure of the gauge space under products into the binary span at excess three, any lattice character killing the all-ones vector is affine in the sign indicators on each of the specified reading cosets. The affine function can vary between cosets.

_Written argument_ · [Mixed PDF](mixed-note.pdf)

### J18 · A quarter of classes must vary

Under the gauge hypotheses of the mixed-product note, if one class admits two absolute scalar contributions, at least a quarter do. Below one half only two forms are possible. The constant case is characterized by free shared signs. The exterior supplies a separate dimension bound on changes of active blocks.

_Written argument_ · [Mixed PDF](mixed-note.pdf)

### J19 · Weight bound from a covering radius

For a binary linear code, an upper bound on the covering radius bounds the mean of λ raised to the Hamming weight for 0 < λ ≤ 1. The estimate uses the ratio of the ordinary and λ-weighted volumes of the same Hamming ball.

_Written argument_ · [Mixed PDF](mixed-note.pdf)

### J20 · How large can an excess-three obstruction be?

Suppressing free shared pairs reduces the search for a rank gap to 11–115 sites. Permitting the specified redrawing of trees with degree parities preserved gives 11–92. Both reductions preserve the rank gap and integer parity. A rank gap alone need not witness a parity failure in the hidden-arm setting.

_Written argument + Finite evidence_ · [Paired PDF](paired-note.pdf) · [Mixed PDF](mixed-note.pdf)

### J21 · Recovering the signs by choosing whole rows

Under unique lifting, a basis method reconstructs the table with d adaptive probes for real dimension d. With at most R sites after free suppression the randomized method uses O(R² log n) probes in expectation. At bounded binary excess the optimal expected order is logarithmic, while a fixed list for every labelled cycle needs at least n probes. One probe gives a whole signing up to reversal.

_Written argument + Finite evidence_ · [Seven PDF](seven-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group B

**When three sites share a sign**

A list of signings can give every even reading exactly once up to reversal while its real span contains extra signings. What changes when every sign point of that span must be included?

### B01 · Three sites give 8, 12 or 16 signings

The 256 indexed tables with one opposite pair per even word consist of 32 triangles, 192 splits and 32 stars. Their real spans admit respectively 8, 12 and 16 signings. In the split cases two even words gain extra explanations. In the stars all four odd words appear.

_Written argument + Finite evidence_ · [Three sign tables](../papers/three-sign-tables.md) · [Port PDF](port-note.pdf)

### B02 · A center test at the first denominator

Let Γ be generated by half-differences of sign rows. An odd-sum integer point z with 2z in Γ is absent exactly when an all-odd normal works modulo eight. This is equivalent to a binary linearity test based at an even reading. When centers exist they form an affine space of dimension n−1−t for binary excess t. The test can miss an obstruction at denominator four.

_Written argument + Finite evidence_ · [Port PDF](port-note.pdf)

### B03 · Three shared arms force a short certificate

For one signing per even reading up to reversal, three distinct sites with one sign in common up to fixed switches force an odd integer point in the span. At most 4(t+1) whole-sign queries suffice without knowing t. The 70-site abstract example takes 272 queries for this procedure. Lean checks the modulo-eight obstruction and the exact-equation corollary.

_Lean component + Written argument + Finite evidence_ · [Port PDF](port-note.pdf) · [ContactBranchParity](../../TetraStereo/Combinatorics/ContactBranchParity.lean)

### B04 · Even-degree vertices in the forest

Merge arms that agree after fixed switches. In the unique direct model the resulting graph is one cycle or a forest. If a forest passes the first denominator test, every even-degree vertex has its unit mask in the binary span of differences. Each integral equation has even coefficient there. This need not mean the sign flips freely in every solution.

_Written argument_ · [Port PDF](port-note.pdf)

### B05 · Reducing a branch to four individual signs

A branching unique direct system exists exactly when a system B(4,k) exists for some k. Four individual signs and k ordinary pair products must specify exactly one signing when their two products match and none otherwise. Given the seven-site classification k is at least seven. A branch therefore needs at least eight tree components and ten sites.

_Written argument_ · [Port PDF](port-note.pdf) · [Seven PDF](seven-note.pdf)

### B06 · The singleton condition costs at least four dimensions

When the span of binary differences contains every even mask supported on the four individual signs, the associated star has binary excess at least four. The last two weight patterns require finite reductions and written exclusions of the surviving lists.

_Written argument + Finite evidence_ · [Port PDF](port-note.pdf)

### B07 · A reduction to paths at excess at most three

For any length bound, universal preservation of integer parity through binary excess three is equivalent to preservation on unions of paths within the same bounds. The same holds for absence of failures at the first denominator. The descent finds smaller failures without excluding every large branching example.

_Written argument + Finite evidence_ · [Port PDF](port-note.pdf) · [Mixed PDF](mixed-note.pdf)

### B08 · Making hidden signs observable with a four-sign system

Conditional on existence of B(4,k), copies along a path would convert the specified partially observed systems into fully observed ones by opening one visible pair and pairing the remaining hidden signs to individual signs. An odd point persists. Its minimum denominator need not persist.

_Written argument_ · [Port PDF](port-note.pdf) · [Join PDF](join-note.pdf)

### B09 · Two remaining tests at unrestricted excess

Does every fully observed unique system whose merged graph consists of paths preserve integer parity? Can any four-sign system satisfy the singleton condition? An affirmative answer to the first and a negative answer to the second are jointly equivalent to universal parity preservation in this model.

_Written argument_ · [Port PDF](port-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group Q

**Which sign changes are really free?**

An arm is one sign in a pair. The direct model counts all sign solutions of homogeneous real equations. It allows each even reading once up to reversal and excludes odd readings. The first test asks for an equation modulo eight with odd coefficients.

### Q01 · Interior signs bounded independently of length

For a path forest with t ≥ 2 hidden bits passing the first test, at most 2^(t−1) − 2 internal signs resist independent reversal. The argument pairs Fourier coefficients and excludes the potential equality case of a weaker bound.

_Written argument_ · [Spectrum PDF](spectrum-note.pdf)

### Q02 · One remaining sign and six labels

At three hidden bits at most one internal sign is active. If one remains, simultaneous path reversals have four to six distinct labels. The bound on labels uses a finite exclusion.

_Written argument + Finite evidence_ · [Spectrum PDF](spectrum-note.pdf)

### Q03 · Endpoint reciprocity with several lifts

Under full even coverage and an all-odd form modulo eight, disjoint neutral changes give reciprocal binary responses. Mutual orthogonality and a quadratic linearization give a recognition test. Equal spans alone do not decide it.

_Lean component + Written argument + Finite evidence_ · [Singleton PDF](singleton-note.pdf) · [ContactEndpointReciprocity](../../TetraStereo/Combinatorics/ContactEndpointReciprocity.lean)

### Q04 · Four reversal labels force free interiors

For passing unique path systems with three hidden bits, four distinct reversal labels cannot support the last active interior. This includes the intersection-closed case under the stated hypotheses.

_Lean component + Written argument_ · [Singleton PDF](singleton-note.pdf) · [ContactEndpointReciprocity](../../TetraStereo/Combinatorics/ContactEndpointReciprocity.lean)

### Q05 · A finite bound for five or six labels

A common orientation constrains the score differences. After removal of free interiors there are at most 15 readings at five labels or 19 at six. The local enumeration counts necessary mask conditions only.

_Lean component + Written argument + Finite evidence_ · [Influence PDF](influence-note.pdf) · [ContactCutResponse](../../TetraStereo/Combinatorics/ContactCutResponse.lean)

### Q06 · Independent reversal through three hidden bits

In the direct model passing the first test forces every shared sign to reverse freely through three hidden bits. Removing such interiors preserves the rank difference and parity question at every denominator. It does not prove the first test passes.

_Lean component + Written argument + Finite evidence_ · [Collapse PDF](collapse-note.pdf) · [ContactSignSplice](../../TetraStereo/Combinatorics/ContactSignSplice.lean) · [Proof status](../../RING_STATUS.md#what-happens-inside-a-path)

### Q07 · Sparse odd witnesses at rank difference one

At three hidden bits and rank gap one, an odd-sum integer point implies one supported on at most half the arms with entries 0 and ±1. A divisibility hypothesis limits the extension to larger gaps.

_Written argument_ · [Collapse PDF](collapse-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group F

**How many sign rows certify a class?**

Use Γ for the lattice generated by half-differences of sign rows and L for integer points in their real span. Length here counts rows in a shortest even representative of one class killed by two in L/Γ.

### F01 · Binary codes as kernels with exact lengths

For a binary code of minimum distance at least three the constructed graph realizes that code as the kernel after imposing equal pair sums. A nonzero word of weight w costs w + 2 rows for even w and w + 3 for odd w. A binary construction need not be a full real sign system.

_Written argument + Finite evidence_ · [Individual PDF](individual-note.pdf)

### F02 · A product parametrizing all nonzero words

An additive bijection from a finite product of nonempty sets to the nonzero elements of a binary vector space has at most one nonsingleton factor. Lean verifies the finite product theorem.

_Lean component + Written argument_ · [Individual PDF](individual-note.pdf) · [ContactPuncturedProduct](../../TetraStereo/Combinatorics/ContactPuncturedProduct.lean)

### F03 · One representative of every translation pair

If a full real sign table selects one member from each pair under a fixed nonzero translation of its binary span, its reduced core has four product-related signs and one to four majority signs. Its half-difference lattice is saturated.

_Written argument_ · [Individual PDF](individual-note.pdf)

### F04 · Why a shortest eight is excluded under full pairing

At three hidden bits eight cannot be the minimum for a class in the direct model. Failure of a six-row minimum for some nonzero class would force a shortest ten. A 34-point local section and the 36-point extension have different cover problems.

_Written argument + Finite evidence_ · [Individual PDF](individual-note.pdf)

### F05 · Forced additive triples in a corrected slice

Assume the affine prediction works outside a central subspace of codimension at least two, all nonzero corrections occur there and t ≥ 3. The lifted relations include a triple. Their incidence rank ρ satisfies log₂(t) < 84ρ + 36.

_Lean component + Written argument_ · [Fibers PDF](fibers-note.pdf) · [ContactIsolatedCharacter](../../TetraStereo/Combinatorics/ContactIsolatedCharacter.lean)

### F06 · Eliminating correction labels simultaneously

Under the corrected-slice hypotheses every relevant class has a representative on at most min(2ᵗ − 2, 2ᵗ + 2 − ρ) rows. At t = 3 six suffice even with a more general projection on that slice.

_Written argument + Finite evidence_ · [Fibers PDF](fibers-note.pdf)

### F07 · Exactly six at every rank gap under full pairing

At three hidden bits in the direct model each nonzero class killed by two has minimum length six and admits a representative with entries 0 and ±1. The proof includes finite exclusions of the possible ten-row minima. Existence of a nonzero class is open.

_Written argument + Finite evidence_ · [Rankseven PDF](rankseven-note.pdf) · [Tennext PDF](tennext-note.pdf) · [Individual PDF](individual-note.pdf) · [Proof status](../../RING_STATUS.md#how-many-rows-certify-one-class)

### F08 · Full reading rank at a shortest representative

With t ≥ 3 hidden bits a full-reading-rank minimum is at most 2ᵗ + 2 for equal-pair-sum binary lifts. Equality forces an ordered structure with a Hamming kernel. For the full real model the bound becomes 2ᵗ in this rank case.

_Lean component + Written argument + Finite evidence_ · [Rankseven PDF](rankseven-note.pdf) · [ContactPairSpectrum](../../TetraStereo/Combinatorics/ContactPairSpectrum.lean)

### F09 · Spectrum and repeated neighbour colours

A spectral inequality for a cube with equally many colours and coordinates in dimensions divisible by four constrains antipodal differences by neighbour collisions. The maximal-span argument uses additional counting and injection hypotheses.

_Lean component + Written argument_ · [Rankseven PDF](rankseven-note.pdf) · [ContactPairSpectrum](../../TetraStereo/Combinatorics/ContactPairSpectrum.lean)

### F10 · The same ten positions with arbitrarily different quotient sizes

Two 64-sign systems agree on every pattern on the same ten positions, with binary rank eight. The real ranks are twelve and eight. Joining m blocks gives quotient order 16ⁱ with i cubic blocks and unchanged joint observations. Hidden dimension grows with m.

_Written argument + Finite evidence_ · [Rankseven PDF](rankseven-note.pdf)

### F11 · One adaptive comparison or three fixed positions

For the matched 64-sign systems every nonzero pattern can be separated by one extra position chosen afterward. The best pair fixed beforehand covers 14 of 15. Exactly 1,534 triples cover all 15. The unlit row cannot be distinguished.

_Finite evidence_ · [Matched sign probes](../papers/matched-sign-probes.md) · [Rankseven PDF](rankseven-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group N

**Predicting signs and recognizing binary carries**

Agreement counts exact predictions of an entire row after fixing one orientation. The paired model and the more general unique-correction model have different thresholds.

### N01 · A gap in attainable agreement rates

For full real sign systems with a unique hidden correction, agreement strictly above 9/16 is 5/8, 3/4 or 1. The imperfect cases reduce to one point, three points in a plane or a six-point circuit after dropping free coordinates. The threshold itself is attainable in the general model.

_Written argument + Finite evidence_ · [Tennext PDF](tennext-note.pdf)

### N02 · A bound from splitting a prediction mask

For any prediction-space mask inducing binary rank excess r across its cut, agreement α satisfies 2α − 1 ≤ 2⁻ʳ. Recombining two solutions uses completeness of the sign table and uniqueness of the correction.

_Written argument_ · [Tennext PDF](tennext-note.pdf)

### N03 · One affine half forces the cycle

Through four hidden bits in the fully paired direct model, correctness on a reading hyperplane alone forces a cycle at arbitrary length. The size of a subset alone is not the hypothesis.

_Lean component + Written argument + Finite evidence_ · [Halfcover PDF](halfcover-note.pdf) · [ContactCellDiameter](../../TetraStereo/Combinatorics/ContactCellDiameter.lean)

### N04 · Recovering weights from cell sums

Replace free signs by zero in each cell of a subcube partition. Under uniform vertex weighting the coordinates are orthogonal and the active weight is half the difference between the corresponding conditional means. A diameter bound follows.

_Lean component + Written argument_ · [Halfcover PDF](halfcover-note.pdf) · [ContactCellDiameter](../../TetraStereo/Combinatorics/ContactCellDiameter.lean)

### N05 · Six failures require seven hidden dimensions

In the fully paired model a six-point affine circuit of failed predictions times free coordinates needs at least seven hidden dimensions. Through four, agreement strictly over 9/16 forces a cycle and perfect prediction.

_Lean component + Written argument + Finite evidence_ · [Sixcircuit PDF](sixcircuit-note.pdf) · [Halfcover PDF](halfcover-note.pdf) · [ContactCircuitRank](../../TetraStereo/Combinatorics/ContactCircuitRank.lean) · [Proof status](../../RING_STATUS.md#when-prediction-forces-a-cycle)

### N06 · Two parity phases require seven hidden dimensions

Given a correct affine half in the fully paired model, different odd cycles at two maximal ordinary split sets require at least seven hidden bits. The proof includes an exclusion on six to eight active ordinary positions.

_Lean component + Written argument + Finite evidence_ · [Phasecover PDF](phasecover-note.pdf) · [ContactPhaseExchange](../../TetraStereo/Combinatorics/ContactPhaseExchange.lean)

### N07 · Balance across subcube decompositions

With common pointwise counts, for every support maximal across decompositions the excess of positive over negative fixed-sign products is independent of the decomposition. A missing support forces zero imbalance.

_Lean component + Written argument_ · [Phasecover PDF](phasecover-note.pdf) · [ContactPhaseExchange](../../TetraStereo/Combinatorics/ContactPhaseExchange.lean)

### N08 · One saturated progression forces every binary carry

Take all steps of one nonzero increment on subset scores. Assume no repeated score touches an edge. Isolated scores have unrestricted multiplicity. If the masks have binary rank r and one path has 2ʳ vertices, every step is a binary carry on whole blocks with suitably oriented power-of-two weights.

_Written argument_ · [Monophase PDF](monophase-note.pdf)

### N09 · Antichains and bounds for ordinary split sets

In the affine-half ring reduction the directed labels satisfy an antichain restriction. The exclusion of two separate singleton markers limits each ordinary split set to at most one quarter of the outside readings, independently of the hidden dimension.

_Lean component + Written argument + Finite evidence_ · [Monophase PDF](monophase-note.pdf) · [ContactMarkerGraph](../../TetraStereo/Combinatorics/ContactMarkerGraph.lean)

### N10 · Does an affine half always force a cycle?

At five and six hidden bits a noncycle above the agreement threshold would have a correct affine half and a fixed odd cycle at all maximal ordinary split sets. Do these necessary restrictions exclude every such system?

_Written argument_ · [Phasecover PDF](phasecover-note.pdf) · [Monophase PDF](monophase-note.pdf)

### N11 · A local recognition theorem for binary carries

With every step of a specified increment drawn and no edge touching a repeated score, a path component fills its own binary span exactly when the changed sets are nested. Every nested stretch on h distinct masks extends to 2ʰ vertices using only those masks.

_Written argument + Finite evidence_ · [Monophase PDF](monophase-note.pdf)

### N12 · The exceptional progression when only the path scores are unique

After grouping coordinates on an affine r-space with globally unique scores 0 through 2ʳ − 1, the only departure from ordinary digits replaces three weights including the unit by four half-integers with an even-parity condition. Ties then touch an edge off that space.

_Written argument_ · [Monophase PDF](monophase-note.pdf)

### N13 · Three quarters is the threshold for a single parity check

Take a progression of globally unique subset scores. If its vertices fill more than three quarters of their binary affine span, grouping positions that change together leaves independent bits or exactly one even-parity check. A bit toggling on every step forces independence. Both conclusions can fail at equality.

_Written argument + Finite evidence_ · [Dense progressions PDF](nonnested-note.pdf)

### N14 · A full step component cannot miss just one vertex at rank four or above

Draw all edges for a fixed nonzero increment, with no repeated score touching any edge. A component of binary rank r ≥ 4 either fills its span or misses at least two vertices. Two missing vertices are attainable. At rank three, seven vertices require grouped weights (3, 5, 6, 7) in half-step units up to the stated symmetries.

_Written argument + Finite evidence_ · [Dense progressions PDF](nonnested-note.pdf) · [Monophase PDF](monophase-note.pdf)

### N15 · Small deficits are governed by binary partitions

In the same component model, let g count the missing vertices out of 2ʳ. If g√r/2ʳ tends to zero with increasing r, eventually the groups are independent, g is even and their oriented weights are 2ʲ(1 + 2bⱼ) in step units. The nonnegative integers bⱼ satisfy Σ 2ʲbⱼ = g/2. Every such list occurs for even g below 2ʳ/4. Lean checks supporting period and counting lemmas.

_Lean component + Written argument + Finite evidence_ · [Dense progressions PDF](nonnested-note.pdf) · [ContactDenseProgression](../../TetraStereo/Combinatorics/ContactDenseProgression.lean)

### N16 · A sharp one-third bound for five ring differences

In the two-cycle reduction with an affine half, five of the seven nonzero differences change a cycle parity. With a component above three quarters spanning that difference’s masks, and either both parities changing or only one odd group weight, its contribution is strictly below one third of outside readings. Partial rings approach the bound.

_Written argument + Finite evidence_ · [Dense progressions PDF](nonnested-note.pdf)

### N17 · Which progressions fit a partial ring?

A rational subset list with distinct sums and at least one unit step embeds for either parity-preserving difference in the two-cycle model. For each of the other five differences a common changing position suffices. These constructions allow missing readings.

_Written argument + Finite evidence_ · [Dense progressions PDF](nonnested-note.pdf)

### N18 · A perfect reading table can miss sign patterns

In a fully paired noncycle with an affine half, fixing one of four reference arms must reveal both omitted and repeated sign patterns for at least one choice of arm. The energy and counting tests allow ties. Every tied score is midway between untied scores that differ within the tie-mask span.

_Lean component + Written argument + Finite evidence_ · [Pairwise measurements PDF](joint-note.pdf) · [ContactSignEnergy](../../TetraStereo/Combinatorics/ContactSignEnergy.lean)

### N19 · At least seventeen hidden dimensions in a four-difference case

In the affine-half reduction, take three two-position supports on one cycle and restrict the nonzero differences, up to sign, to Y ± Z and X ± Y in the note’s coordinates. All four must occur. Removing inactive groups leaves real codimension one, binary excess at least 17 and at least 18 active ordinary positions. Attainment is open.

_Lean component + Written argument + Finite evidence_ · [Pairwise measurements PDF](joint-note.pdf) · [ContactExteriorPartition](../../TetraStereo/Combinatorics/ContactExteriorPartition.lean) · [ContactExteriorIncidence](../../TetraStereo/Combinatorics/ContactExteriorIncidence.lean)

[Back to the guide](#how-to-read-this-map)

## Group K

**What an observed table reveals about an integer lattice**

For a sign table closed under reversal, take the integer points of its real span modulo the lattice generated by half-differences of rows. These classes measure which integer changes the rows cannot generate. Total parity is a separate test on the classes.

### K01 · A narrow cut cannot separate a smallest failure

In the fully paired direct model, separate the sign coordinates into connected covariance components. For each of three failures minimized separately, every nontrivial cut splits at least eight sites. A smallest failure on at most ten sites has connected covariance. The three tests concern an odd point whose double lies in the generated lattice, an odd integer point in the span, and a rank gap.

_Lean component + Written argument_ · [Lattice gaps PDF](seam-note.pdf) · [ContactFactorSeam](../../TetraStereo/Combinatorics/ContactFactorSeam.lean)

### K02 · The same vector space gives the missing classes and the rank gap

In the bipartite family, select indexing components with even vertex totals on both sides. Subject to the note’s exclusion of selections with total two in either part, this binary space gives the quotient and the affine relations on pinned rows. Its dimension is the real rank minus the binary rank. The sign covariance graph is connected.

_Written argument + Finite evidence_ · [Lattice gaps PDF](seam-note.pdf)

### K03 · Exactly how large a gap can hide behind binary coverage?

For h vertices per side, a power of two at least four, the maximum gap in this family is ⌊(2h − 3)/5⌋. A single binary complement gives exact coverage at either internal reading. At h = 64 the 101-edge example has ranks 128 and 103 and 33,554,432 quotient classes.

_Written argument + Finite evidence_ · [Lattice gaps PDF](seam-note.pdf) · [One decoder PDF](one-decoder.pdf)

### K04 · One decoder can coexist with every rank gap

At 2h − 3 edges put D = ⌊(2h − 3)/5⌋. Permute the right endpoints of D selected edges. The decoder output for each input, degrees and real rank stay fixed. The lattice quotient is the binary fixed space of the permutation. The gap counts cycles, including fixed points. Port signs can change.

_Written argument + Finite evidence_ · [One decoder PDF](one-decoder.pdf) · [Lattice gaps PDF](seam-note.pdf)

### K05 · The least number of edges for each gap

In the bipartite family the least edge count for gap g is the smallest odd integer at least 2h − g − 2. At h = 64, 101 edges force gap 25, while 125 edges permit every gap from 1 to 25. Uniformly permuting all 25 endpoints gives 26 classes on average.

_Written argument + Finite evidence_ · [One decoder PDF](one-decoder.pdf)

### K06 · What would the opposite real equations need to hide?

For the specified sharp constructions, no opposite real factor on the exposed ports alone can work. With extra internal sites it must itself fail the first parity test. For h ≥ 8 the number of internal sites k obeys 2ᵏ ≥ max(h/2, h − ν), where ν is the indexing graph’s maximum matching size.

_Written argument_ · [Lattice gaps PDF](seam-note.pdf)

### K07 · All finite abelian groups with identical observed columns

Allow hidden arms in the real sign model. For any finite collection of finite abelian groups, each can occur as the entire quotient with the observed sign columns, positions and row labels held fixed. Total parity and two observed parity characters can be prescribed independently. Worst-case size grows logarithmically in the largest group order.

_Written argument + Finite evidence_ · [Observed signs PDF](mate-note.pdf)

### K08 · Binary simplices with only their own vertices in the cube

The pinned rows give a binary simplex with any prescribed finite abelian edge quotient. Its entire affine span meets the binary cube exactly in the vertices. The ambient dimension can exceed the dimension of the simplex.

_Written argument_ · [Observed signs PDF](mate-note.pdf)

### K09 · The exact cost of a law on selected sites

Record both signs at each of m sites with at least one further site and allow unpaired arms. Exactly the reversal-invariant dyadic laws with jointly uniform pair products occur. If the least common denominator is 2^q, the minimum total site count is q. The note gives sufficient conditions to prescribe the hidden group at that minimum.

_Written argument + Finite evidence_ · [Observed signs PDF](mate-note.pdf)

### K10 · A basis made of differences of disjoint pairs

For d labels affinely spanning r binary dimensions, repetitions allowed, d ≥ 2r + 1 guarantees r disjoint pairs whose differences form a basis. At d = 2r with r positive, this holds exactly when the sum of all labels is nonzero. The latter boundary is a written proof.

_Lean component + Written argument_ · [Observed signs PDF](mate-note.pdf) · [ContactPairExchange](../../TetraStereo/Combinatorics/ContactPairExchange.lean)

### K11 · Four exposed signs control arbitrary codes and distributions

The four-port problem B₄ asks for a real homogeneous system with four exposed signs and one internal signing for each compatible prescription of exposed signs and internal pair products. Its existence is equivalent to realizing all eligible fixed binary code directions up to translation, or every reversal-invariant dyadic law on distinct positions under full pairing. A three-site test law already suffices.

_Written argument_ · [Observed signs PDF](mate-note.pdf)

### K12 · Can a fully paired real system realize the four ports?

A positive answer to B₄ would let every finite abelian group occur as a direct summand of a fully paired quotient. A separate five-edge analysis excludes a complement with just one internal site. Neither the binary decoder nor a construction with hidden arms settles B₄.

_Written argument_ · [Observed signs PDF](mate-note.pdf) · [Lattice gaps PDF](seam-note.pdf) · [Hidden signs PDF](centers-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group A

**How many hidden signs a real equation needs**

The visible words must be exactly the projection of all sign solutions. Requiring one hidden assignment per accepted word changes the optimization problem. The unpaired auxiliary signs here differ from the hidden dimensions in the fully paired model.

### A01 · When covariance recovers an entire finite table

For all points of a known finite product satisfying real affine equations, the mean plus the covariance image recovers the affine hull. Intersect it with the product to recover the table. Under uniform sampling, connected components of the nonzero cross-covariance graph give the finest independent factors.

_Written argument_ · [Pairwise measurements PDF](joint-note.pdf)

### A02 · The minimum cost of one parity constraint

For n ≥ 3 visible signs with prescribed product, the minimum number of auxiliary bits is ⌈log₂ ⌈n/2⌉⌉ even with unique witnesses. At the minimum every equation is a multiple of one scalar equation. Visible columns of rational rank d ≥ 2 require at least 2^(d − 2)(n − d + 2) settings, with sharpness for settings used.

_Written argument + Finite evidence_ · [Pairwise measurements PDF](joint-note.pdf)

### A03 · A counter bit can be invisible to every visible sign

For the note’s canonical counter and uniform sampling of accepted words, bit j starting at zero has zero covariance with every visible sign exactly at n congruent to 2^(j + 1) modulo 2^(j + 2). One such bit occurs at each even length that is not a power of two. The full covariance graph is connected.

_Written argument + Finite evidence_ · [Pairwise measurements PDF](joint-note.pdf)

### A04 · The first price of unique witnesses

Among nonempty binary affine relations, the first difference in the two minimum bit budgets occurs at eight visible signs. Up to switches and permutations the products on disjoint blocks of sizes 2, 3 and 3 must agree. Existence costs three hidden signs and uniqueness costs four. The census finds 1,120 such relations out of 7,866,259 at eight signs.

_Written argument + Finite evidence_ · [Hidden signs PDF](centers-note.pdf) · [Equal products PDF](triples-note.pdf)

### A05 · Bounding the search for a hidden representation

The note classifies the possible reduced codes through three hidden signs. For a lift using m ≥ 1 hidden signs, reduction leaves fewer than 15 times 2ᵐ essential visible coordinates. This gives a finite decision procedure in principle. The constructor implements the small cases and may leave larger minima unresolved.

_Written argument + Finite evidence_ · [Hidden signs PDF](centers-note.pdf)

### A06 · Identical group and decoder, different costs of testing parity

With D marked endpoints in the permutation family and g cycles, consider the masks having even sum on each cycle. The least hidden cost over those permutations is ⌈log₂ max(1, 1 + ⌈D/2⌉ − g)⌉. For D ≤ 3g + 3 all integers up to ⌊(D − g)/2⌋ from that minimum occur and none higher. At D = 25 and g = 19 the costs are 0, 1, 2 and 3.

_Written argument + Finite evidence_ · [Hidden signs PDF](centers-note.pdf) · [One decoder PDF](one-decoder.pdf)

### A07 · Twelve smaller parity tests restrict one four-port table

In the abstract four-port model, if all twelve middle sections pass the first denominator test, at least twelve of sixteen two-pattern sections have strictly smaller binary excess. All exceptions have a common direction. An abstract example passes all middle tests and has an odd point in the combined table.

_Lean component + Written argument + Finite evidence_ · [Hidden signs PDF](centers-note.pdf) · [ContactPortCenters](../../TetraStereo/Combinatorics/ContactPortCenters.lean)

### A08 · The 28 extra witnesses are unavoidable

For k disjoint triples with equal products, k hidden signs suffice and are necessary for k ≥ 2. For 3 ≤ k ≤ 6 every minimum system gives the same joint solutions up to the allowed relabellings and switches. Unique witnesses cost one more. With one sign pinned there are 4ᵏ words and 1 + 3ᵏ doubles, giving 92 solutions over 64 words at k = 3.

_Written argument + Finite evidence_ · [Equal products PDF](triples-note.pdf) · [Hidden signs PDF](centers-note.pdf)

### A09 · Recovering projected counts from repeated witnesses

The shared residual construction counts witnesses by an interval of integer shifts even for overlapping or repeated positions. Reciprocal weights recover counts under visible filters. For the pinned three-triple example, summing 16 switched counts and dividing by 23 works. Sixteen is minimal under the specified nonnegative averaging rule.

_Lean component + Written argument + Finite evidence_ · [Equal products PDF](triples-note.pdf) · [ContactSharedResidual](../../TetraStereo/Combinatorics/ContactSharedResidual.lean)

### A10 · Convex constraints force the same residual

For independent signs in disjoint blocks of any lengths, a convex residual constraint containing both canonical constant vectors and projecting exactly to equal products forces equality of the accepted residuals. The overlap case requires closure of the attainable set. Lean checks supporting descent and equality lemmas.

_Lean component + Written argument_ · [Residues PDF](reslift-note.pdf) · [ContactResidueDescent](../../TetraStereo/Combinatorics/ContactResidueDescent.lean)

### A11 · Rigidity from a graph of coefficient lengths

For k ≥ 3 disjoint triples and a scalar lift with k hidden signs, choose two coefficient magnitudes a and b per block. Connect their absolute difference to their sum. A connected graph forces the standard joint solutions. Exactly two positive tree components with no zero component are impossible.

_Written argument + Finite evidence_ · [Length graphs PDF](lengths-note.pdf) · [Equal products PDF](triples-note.pdf)

### A12 · Do all larger minimum lifts have the standard witnesses?

For more than six disjoint triples, the rigidity proof covers lifts with at most five exceptional blocks under the specified within-block equality, plus the graph cases in the companion note. General rigidity at the minimum budget remains open.

_Written argument_ · [Equal products PDF](triples-note.pdf) · [Length graphs PDF](lengths-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group U

**Residues, empty simplices and short zero sums**

Translate a lattice simplex vertex to zero. Its edge quotient compares all lattice points in its linear span with the integer span of its edges. An empty simplex has no lattice points besides its vertices. A restriction on selected faces can be weaker.

### U01 · One representative per occupied residue class

Fix a convex set containing integer points. An arbitrary representative from each occupied class modulo m ≥ 2 recovers their real affine span. The representative difference lattice has index coprime to m in the full difference lattice. The associated saturation quotients agree on the primary parts at primes dividing m.

_Lean component + Written argument_ · [Residues PDF](reslift-note.pdf) · [ContactResidueDescent](../../TetraStereo/Combinatorics/ContactResidueDescent.lean)

### U02 · Every real dimension and binary primary quotient at fixed residues

Now vary the convex set but fix q distinct binary residues of affine rank r in n coordinates. The possible real dimensions d run from r to min(n, q − 1). The 2-primary quotient has exactly d − r nontrivial factors, of arbitrary power-of-two orders. The construction uses exactly q integer points.

_Written argument + Finite evidence_ · [Residues PDF](reslift-note.pdf)

### U03 · The logarithmic deficit for empty lattice simplices

The deficit of the maximum cyclicity rank from dimension d equals the smallest affine rank of d + 1 points over some prime field with only constant zero sums of prime length, repetitions allowed. This puts the deficit between ⌈log₄(d + 1)⌉ and ⌈log₂(d + 1)⌉. The note addresses Abend and Schymura’s Question 5.2 using Zakharov’s bound.

_Written argument_ · [Residues PDF](reslift-note.pdf)

### U04 · Twenty dimensions with exact maximum cyclicity rank

The maximum number of generators for the quotient of an empty d-simplex is d − 4 for d from 10 through 19 and d − 5 for d from 35 through 44. The proof combines a polynomial estimate with finite cap data. The separate ten-site argument handles d = 9.

_Written argument + Finite evidence_ · [Residues PDF](reslift-note.pdf) · [Dimension nine PDF](sixth-note.pdf)

### U05 · Realizing arbitrary exponents together

The group theorem gives necessary and sufficient prime-rank bounds for empty simplices in dimensions 1–8, 10–19 and 35–41. Arbitrary exponents are allowed and the bounds are attained simultaneously. In dimension eight the limits are four for the 2-rank and five at every odd prime.

_Written argument + Finite evidence_ · [Simplex groups PDF](nine-note.pdf)

### U06 · The prismatic nines

For every odd prime through 419, nine sites of affine rank three with only constant zero sums of prime length are exactly the prismatic nines of the note. A four-four-one slice criterion characterizes the prismatic case at every odd prime among qualifying nines. Classifying all extremal nines beyond 419 is separate.

_Written argument + Finite evidence_ · [Simplex groups PDF](nine-note.pdf)

### U07 · Ten sites give a sharp support bound at every modulus

For ten labels in (ℤ/n)³ with n ≥ 2, seek a zero sum of n entries, with repetitions and at least two distinct labels. The worst-case minimum support is two at even n, three at odd multiples of three, six at 19 and 31, and five elsewhere. The proof uses exhaustive finite checks, symbolic reductions and an external classification.

_Written argument + Finite evidence_ · [Dimension nine PDF](sixth-note.pdf) · [Simplex groups PDF](nine-note.pdf)

### U08 · The group classification in dimension nine

An empty lattice 9-simplex admits exactly the finite abelian groups requiring at most five generators. The same group classification follows from emptiness of all five-dimensional faces alone. The ten-site proof uses the finite classification through 419 and symbolic arguments for larger primes.

_Written argument + Finite evidence_ · [Dimension nine PDF](sixth-note.pdf) · [Simplex groups PDF](nine-note.pdf) · [Residues PDF](reslift-note.pdf)

### U09 · An exact zero-sum test for prescribed empty faces

In dimension d, take invariant factors qᵢ dividing a common n. A quotient with those factors occurs with specified faces empty exactly when d + 1 labels in the product of cyclic groups of orders n/qᵢ avoid nonconstant length-n zero sums on those faces. The labels need not generate the product.

_Written argument_ · [Dimension nine PDF](sixth-note.pdf)

### U10 · Which exceptional odd ranks can coexist with binary rank?

For lattice 9-simplices with all four-dimensional faces empty, fixing odd prime rank six allows 2-rank at most five at 19 and four at 31. Both maxima are attained. Testing 43 binary and 28 exceptional odd configurations gives 1,204 pairs. A weight enumerator alone can miss the distinction.

_Written argument + Finite evidence_ · [Dimension nine PDF](sixth-note.pdf)

### U11 · How large can a set with only constant zero sums be?

For length-n sums in (ℤ/n)³, allowing repetitions, the largest set with no nonconstant zero sum has size eight at every even n ≥ 2 and nine at every odd n ≥ 3. This weak zero-sum statement concerns sets with unrestricted repetition in the test.

_Written argument + Finite evidence_ · [Dimension nine PDF](sixth-note.pdf) · [Simplex groups PDF](nine-note.pdf)

[Back to the guide](#how-to-read-this-map)

## Group O

**When separate rings close but the whole structure cannot**

Several paths can agree on a visible letter while requiring incompatible depths. These questions concern a specified projection or graph of constraints. The examples with labelled alkene steps are synthetic.

### O01 · A forced Z that every separate ring test misses

On three bridges, setting all eight sites to E forces absolute cap-depth differences of 0, 5.12 and 5.20 Å in the three pair tests. Each test passes by itself. The full projection allows 16 words and 1,440 anchored lifts. Every full word has Z at site eight. With flat bonds held flat the exact independent shoulder-error threshold for a new signing is 1/300 Å.

_Written argument + Finite evidence_ · [Overlapping rings PDF](overlap-note.pdf)

### O02 · A ring basis whose tables can be joined exactly

For any finite constraint graph use an undirected depth-first spanning forest. Its fundamental cycle vertex sets, bridge pairs and isolated vertices admit a running-intersection tree and contain every constraint scope. Two passes removing rows without support on the shared variables leave exactly the global projections.

_Written argument_ · [Overlapping rings PDF](overlap-note.pdf)

### O03 · Exactly which spanning trees work for independent signed jumps?

Pairwise agreement on intersections of nonempty fundamental-cycle tables suffices universally exactly when their tree paths have no cyclic obstruction to β-acyclicity. The converse needs only magnitudes 0, 1 and 2. Bridge choices must also be nonempty.

_Written argument_ · [Overlapping rings PDF](overlap-note.pdf)

### O04 · Signed counts on cycles reconstruct actual edge signs

Heights with prescribed absolute edge differences exist exactly when additive signed counts by positive size can be assigned to the integer cycle lattice. Each simple cycle must have zero weighted sum, counts bounded by its multiplicities and the matching parities. Every such map comes from individual edge steps.

_Written argument_ · [Overlapping rings PDF](overlap-note.pdf)

### O05 · Which graphs or measurement sets make independent cycle tests exact?

For finite simple graphs with labels from 0 through m, separate closure always suffices at m = 1, exactly on graphs without a K₄ minor at m = 2, and exactly on cyclically orientable graphs for m ≥ 3. With a fixed finite positive size set and zero allowed, universal sufficiency requires and is implied by rational independence. On graphs without a K₄ minor, each minimal dependence must have primitive coefficient length three, which also suffices.

_Written argument_ · [Overlapping rings PDF](overlap-note.pdf)

### O06 · No fixed number of rings suffices to detect every forced letter

For any k a planar junction graph can force one Z even though changing it to E admits a simultaneous realization on every union of at most k simple cycles. Two positive jump magnitudes as close in ratio as desired suffice when path length can grow.

_Written argument_ · [Overlapping rings PDF](overlap-note.pdf)

### O07 · An inward assignment needs a shared reference

A signed ratio using an arm triangle and opposing reference is affine invariant under the stated nondegeneracy assumptions. One phosphorus refinement has entries with opposite local volume signs and the same inward assignment relative to the basal ring. Four coordinate replays separate printed, calculated and crystal geometries.

_Written argument + Finite evidence_ · [Overlapping rings PDF](overlap-note.pdf) · [Pascal bridges](../papers/pascal-bridges.md)

[Back to the guide](#how-to-read-this-map)

## Group W

**Ideal six-rings and the limits of local orientation tests**

Use straight unit carbon bonds in three dimensions with ideal tetrahedral angles and free torsions. The signs are indexed orientations. Distance cutoffs and hydrogen saturation are additional hypotheses. None of these models assigns CIP priorities.

### W01 · Two shared bonds make the local geometry discrete

Two six-rings sharing a two-bond path obey a sum-of-squares identity that forces parallel translated spans. In three dimensions the far sites have only the chair or specified boat choices. For open strips this gives a planar walk with turn cosine 1/3 and an explicit reconstruction. The alignment bound has formal support.

_Lean component + Written argument_ · [Six-ring strip PDF](cages-note.pdf) · [HexagonResults](../../TetraStereo/Combinatorics/HexagonResults.lean)

### W02 · Five hands are impossible together and any four can fit

On the seven-rung, 21-carbon strip, the interior word −+++− in the note’s order forces two sites to coincide. Dropping one sign gives 2, 4, 4, 4 or 2 labelled placements up to proper rigid motion. The best minimum over all distinct sites is 1/9 for either outer release and 1 for the others. Lean checks the obstruction, releases, thresholds and planar counts. The spatial orbit interpretation is written.

_Lean component + Written argument + Finite evidence_ · [Six-ring strip PDF](cages-note.pdf) · [HexagonStripThreshold](../../TetraStereo/Combinatorics/HexagonStripThreshold.lean) · [HexagonEnumeration](../../TetraStereo/Combinatorics/HexagonEnumeration.lean)

### W03 · No fixed bound on signs per test

For every k a strip with L = 132(k + 2) steps per rail has an impossible assignment whose every restriction to at most k recorded signs extends on that same graph. Thus no conjunction of bounded-size tests on those signs can decide feasibility at all lengths. Auxiliary state can still help.

_Lean component + Written argument_ · [Six-ring strip PDF](cages-note.pdf) · [HexagonEmbedded](../../TetraStereo/Combinatorics/HexagonEmbedded.lean) · [HexagonResults](../../TetraStereo/Combinatorics/HexagonResults.lean)

### W04 · A positive tolerance for every strip size

For the unbounded family, errors up to (12L²)⁻² in each squared bond length and each local bond dot product preserve the obstruction at minimum nonbonded distance 4/5. The permitted error shrinks with the length. Exact repairs remain feasible.

_Lean component + Written argument_ · [Six-ring strip PDF](cages-note.pdf) · [HexagonStability](../../TetraStereo/Combinatorics/HexagonStability.lean)

### W05 · A sharp change from arbitrarily large tests to pairs

On strips with L ≥ 5, include all nonbonded carbon pairs, even at graph distance two. For inclusive minimum distance r ≤ 1, test size is unbounded over lengths. For 1 < r ≤ √(8/3), exactly eight words remain, with alternating interior and free ends. Pair tests suffice. Above √(8/3) no placement exists. A strict inequality moves each boundary to the next case.

_Lean component + Written argument_ · [Six-ring strip PDF](cages-note.pdf) · [HexagonClearance](../../TetraStereo/Combinatorics/HexagonClearance.lean) · [HexagonResults](../../TetraStereo/Combinatorics/HexagonResults.lean)

### W06 · A finite reconstruction test for a covering family of six-rings

Join six-cycles sharing at least two consecutive bonds. If a component of two or more cycles covers every carbon site, there is a search using one binary choice per undecided ring and exact rational operations. With f undecided rings the cost is 2^f times a polynomial in graph size. Every bond need not be covered.

_Written argument_ · [Six-ring strip PDF](cages-note.pdf)

### W07 · When contacts force a boat, a cage or a unique realization

With the specified hydrogen saturation and strict contact bounds, a boat in a nonsingleton component is characterized by sharing three successive bonds with another six-ring. A covering component permits a polynomial test and at most one realization up to all isometries and exchange of hydrogens on one parent. Stronger cutoffs force a two-edge overlap to contain adamantane or the specified 18-carbon bridged iceane cage.

_Written argument_ · [Six-ring strip PDF](cages-note.pdf)

### W08 · One-sided bounds force an ideal adamantane cell

On a tetrahedron with every edge subdivided once, bond lengths at most one and two-step squared spans at least 8/3 force the ideal cell. For arbitrary data let S be four times the squared-bond sum minus the squared two-step-span sum. Each squared bridge deviation from its predicted sum of centred vertices is at most 5S/16, sharply.

_Lean component + Written argument_ · [Six-ring strip PDF](cages-note.pdf) · [HexagonStress](../../TetraStereo/Combinatorics/HexagonStress.lean) · [ContactAdamantane](../../TetraStereo/Combinatorics/ContactAdamantane.lean)

### W09 · A handedness test summing six directed paths

On the dibarrelane core, a sum of scalar triple products over six graph-defined paths is invariant under relabelling and changes sign under reflection. The ideal model gives zero. The deposited acid 9 coordinates give a nonzero value that keeps its sign through the stated 0.037 Å displacement bound. This is a sufficient test on that geometry.

_Written argument + Finite evidence_ · [Six-ring strip PDF](cages-note.pdf)

[Back to the guide](#how-to-read-this-map)
