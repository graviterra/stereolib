# What can a few measurements tell us about a ring?

Imagine comparing two structures. You may swap the names of the two hydrogens on a carbon, provided you use that choice throughout. In one ideal ring family, the best possible agreement gives exactly the same error for every distinct pair. **Count how many assignments achieve that best agreement and the structures become distinguishable.**

[**Try the 72-carbon decoder**](https://www.graviterra.org/stereolib#sl-counts) · [Read the geometric derivation](gauge/ideal.md) · [Start with a six-site example](choice/) · [Research library](../)

[**One base for every ring**](../one-base-for-every-ring.pdf) · [**What an optimal reading must forget**](../what-an-optimal-reading-must-forget.pdf) · [Lean proofs and sources](https://github.com/graviterra/mathematics/tree/main/preprints/ring-readings/2026-12-16/)

Take four unit rods joined in a loop. Two readings at +1 and −1 recover its shape up to proper motion and the eight ring symmetries. Each reading alone loses information. With one continuous invariant reading, a gain limit of one and error of ±1.5, every optimum must ignore the shorter diagonal. The loss measures ambiguity in sorted squared diagonals.

[**One direction and four marks determine a spatial ring**](../four-marks.pdf) · [Try a flip](https://www.graviterra.org/discoveries#four-marks) · [Proofs and data](https://github.com/graviterra/mathematics/tree/main/preprints/four-marks/2026-12-16) · [Lean theorem](../../../TetraStereo/Combinatorics/UniversalMolFluxDepthRingPhysical.lean)

The fixed projection forces a run of equal depth steps. The remaining signs encode four indistinguishable tokens on a path.

## Further studies with separate proof packages

[One plane for a twisted alkene](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/universal-twist/) · [How many poses decide a shared orientation?](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/universal-pose/) · [A forced direction of degree eight](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/universal-patch/) · [Motion and hidden measurements](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/)

## Eighteen studies and their evidence

| Question | Result and assumptions | Reproduce |
| --- | --- | --- |
| [**Which tests certify closure throughout an interval?**](guard/) | In a labelled cube, a strict local angle test excludes one interior bond length. Every rational length in the specified interval passes. | [Guide](guard/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-guard.zip) |
| [**Can every rational length test pass?**](design/) | A three-length design permits its requested Z reading everywhere in a closed box except at one point with an irrational coordinate. | [Guide](design/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-design.zip) |
| [**What can a complete E/Z table recover?**](binary/) | In the signed-jump model, the complete feasibility table determines the signed counts. Counts on the intact graph can still hide differences after deletion. | [Guide](binary/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-binary.zip) |
| [**What changes when all fifteen sites need room?**](packing/) | Extending unit clearance from six junctions to all fifteen sites raises the minimum cosine error for nine bridge bends from about 0.028472 to 0.060286. | [Guide](packing/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-packing.zip) |
| [**How much room do six junctions need?**](hinges/) | Nine unit-arm bridges permit unit separation between six junctions at a sharp cosine error of about 0.028472. | [Guide](hinges/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-hinges.zip) |
| [**Can every triangle agree while chirality changes?**](modes/) | Two ideal rings share all 1,656,360 unordered triangle shapes, including hydrogens. Only one is chiral. | [Guide](modes/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-modes.zip) |
| [**Can three distances identify a chair?**](noise/) | In an equilateral, equiangular six-ring with bond angles above 60°, three opposite squared distances fix all fifteen pair distances unless the three coincide. | [Guide](noise/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-noise.zip) |
| [**How much must one arm remember?**](orbits/) | One five-site ring has two chiral path components, yet an exact one-way closure test requires a continuum of distinct messages. | [Guide](orbits/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-orbits.zip) |
| [**What does three-dimensional space force?**](choice/) | Twelve squared distances force a thirteenth to equal 2. With a fourth dimension, distinct sites and the same inputs, any positive value through 4 works. | [Guide](choice/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-choice.zip) |
| [**What if the best error always ties?**](gauge/) | For distinct classes at radius eight, squared-distance comparisons give 97 optimal assignment counts. Four adaptive comparisons identify any of 2,048 classes. Three can fail. | [Guide](gauge/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-gauge.zip) |
| [**Can every window have a unique match and still disagree?**](path/) | On one 72-carbon example all 72 maximal five-bond windows have unique hydrogen matches. Four shorter observations rule out any global assignment. | [Guide](path/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-path.zip) |
| [**What do three anchors determine?**](plane/) | Complete readings to three noncollinear anchors reduce a recovery problem to connectivity. Missing anchor readings can change the problem. | [Guide](plane/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-plane.zip) |
| [**When do five sites suffice?**](atlas/) | In 3D, five-label tests suffice if all restrictions share complete squared distances and a single assignment of signs on all ordered quadruples. Four labels can fail. | [Guide](atlas/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-atlas.zip) |
| [**Can a distant contact block a flip?**](contacts/) | In a six-site example both endpoint poses survive a tighter separation requirement, yet the motion between them disappears. | [Guide](contacts/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-contacts.zip) |
| [**Which distances can be maximized together?**](flip/) | With side bounds alone a common origin suffices for a closed chain. Moving one measurement to a different origin can break simultaneous attainment. | [Guide](flip/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-flip.zip) |
| [**When can a ring change shape?**](energy/) | For the stated energy model, barriers above both endpoints come from a finite set. A limiting barrier can be unattainable. | [Guide](energy/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-energy.zip) |
| [**Can all rings share one geometry?**](geometry/) | Use a single coordinate for each shared atom. A finite polynomial model gives a decision problem and a 14-carbon example with explicit hydrogens. | [Guide](geometry/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-geometry.zip) |
| [**Can five turns force a collision?**](cages/) | On a 21-carbon strip, 88 of 128 turn words give embeddings. Freeing one of the five specified turns gives 2, 4, 4, 4 or 2 completions, in order. | [Guide](cages/replay.md) · [ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/cage-proofs.zip) |

The expanded [strip paper](cages/cages-note.pdf) accompanies the exact 21-carbon count. The [earlier edition](../cages-note.pdf) and its evidence remain available. Download the ZIP for a study before running the replay commands. The example data, helper programs and archived logs use paths relative to the extracted folder. Open local HTML files in a browser.

## What was checked

These eighteen entry files contain **1,088 kernel-authority checks**, counting repeated assertions. Check the named Lean statements for assumptions. Mathematical arguments in the notes, finite searches, numerical simulations and interactive illustrations have different scopes. For example, [the decoder](gauge/) combines formal reductions with exact computations for the chosen geometry. Rounding can destroy ties. Its counts have no assumed laboratory readout.

### Eight more proof entry points

These eight files add 223 checks to the 865 in the first ten. The table counts `assert_kernel_only` commands in the named entry files. Read the linked notes for the distinction between the formal statements and worked examples.

| Study | Lean entry | Checks |
| --- | --- | ---: |
| [How much must one arm remember?](orbits/) | [UniversalOrbitResults](../../../TetraStereo/Combinatorics/UniversalOrbitResults.lean) | 30 |
| [Can three distances identify a chair?](noise/) | [UniversalNoiseResults](../../../TetraStereo/Combinatorics/UniversalNoiseResults.lean) | 22 |
| [Can every triangle agree while chirality changes?](modes/) | [UniversalModeResults](../../../TetraStereo/Combinatorics/UniversalModeResults.lean) | 30 |
| [How much room do six junctions need?](hinges/) | [UniversalHingeResults](../../../TetraStereo/Combinatorics/UniversalHingeResults.lean) | 31 |
| [What changes when all fifteen sites need room?](packing/) | [UniversalPackingResults](../../../TetraStereo/Combinatorics/UniversalPackingResults.lean) | 31 |
| [What can a complete E/Z table recover?](binary/) | [UniversalBinaryResults](../../../TetraStereo/Combinatorics/UniversalBinaryResults.lean) | 31 |
| [Can every rational length test pass?](design/) | [UniversalDesignResults](../../../TetraStereo/Combinatorics/UniversalDesignResults.lean) | 20 |
| [Which tests certify closure throughout an interval?](guard/) | [UniversalGuardResults](../../../TetraStereo/Combinatorics/UniversalGuardResults.lean) | 28 |

Each public ZIP has an internal SHA-256 manifest. [Verify the downloads](../packages/SHA256SUMS) before extracting. The saved builds used the development checkout and its dependency cache. Read the [resource limits](../../../BUILDING.md) before considering any Lean replay.

The models specify the permitted measurements, motions and relabelings. Their results do not certify a universal chemical naming procedure or establish the physical stability of every example. Historical priority has not been established for these studies.
