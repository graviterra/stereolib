# What can a few measurements tell us about a ring?

Imagine comparing two structures. You may swap the names of the two hydrogens on a carbon, provided you use that choice throughout. In one ideal ring family, the best possible agreement gives exactly the same error for every distinct pair. **Count how many assignments achieve that best agreement and the structures become distinguishable.**

[**Try the 72-carbon decoder**](https://www.graviterra.org/stereolib#sl-counts) · [Read the geometric derivation](gauge/ideal.md) · [Start with a six-site example](choice/) · [Research library](../)

## Ten studies and their evidence

| Question | Result and assumptions | Reproduce |
| --- | --- | --- |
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

These ten entry files contain **865 kernel-authority checks**, counting repeated assertions. Check the named Lean statements for assumptions. Mathematical arguments in the notes, finite searches, numerical simulations and interactive illustrations have different scopes. For example, [the decoder](gauge/) combines formal reductions with exact computations for the chosen geometry. Rounding can destroy ties. Its counts have no assumed laboratory readout.

Each public ZIP has an internal SHA-256 manifest. [Verify the downloads](../packages/SHA256SUMS) before extracting. The saved builds used the development checkout and its dependency cache. Read the [resource limits](../../../BUILDING.md) before considering any Lean replay.

The models specify the permitted measurements, motions and relabelings. Their results do not certify a universal chemical naming procedure or establish the physical stability of every example. Historical priority has not been established for these studies.
