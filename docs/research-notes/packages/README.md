# Research packages

[**Manuscript verification packages**](../../manuscript/#verification-packages) include the two draft editions, original and cumulative replays, an index of 42 nested ZIPs and 18 supplementary downloads. Those packages are separate from the 108 study ZIPs in this directory.

**[15 later ring studies](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-observations/2026-12-16/)** are distributed by Graviterra Mathematics with [separate checksums](https://github.com/graviterra/mathematics/blob/4d25dc41a6e94b6792d01b787358a358416ae8ea/verification/records/ring-observations.sha256). The [three-count recovery package](https://github.com/graviterra/mathematics/tree/4d25dc41a6e94b6792d01b787358a358416ae8ea/preprints/ring-witnesses/2026-12-16/) settles the question about fixed times in the earlier 210-site paper. Extract each package separately to keep the correct version of its Lean dependencies.

Download a ZIP for the study you want to reproduce. Each contains the matching note, a replay guide, study files and a SHA-256 manifest. Some experiments also need external software or datasets named in the guide. Lean checks require the [bounded build procedure](../../../BUILDING.md) in a compatible checkout.

[Browse the notes](../README.md) · [Download all checksums](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/SHA256SUMS) · [Research scope](../../../RING_STATUS.md)

Extract each archive into a separate directory, open its README or START-HERE file and run `sha256sum -c SHA256SUMS` from that directory. Keep the downloaded list of ZIP checksums outside the extracted directories.

These public editions preserve the study data and replay inputs. The guides point to the standalone notes. Local workstation paths in build logs have been abbreviated. The triene format check includes the calibration test from the revised note. The two isotope-transfer downloads cover complementary experiments.

## Ring geometry

The [eighteen geometry studies](../geometry/) brought the original collection of 87 packages to 105 downloads. The dimension-six zero-sum package and the [ring symmetry release](ring-branching.zip) brought the total to 107. The [failure and population supplement](ring-counts.zip) brings it to **108**. The manuscript archive records the earlier count of 97. The eight additions cover handedness, measurement error, chirality, clearance, reconstruction and design.

The [Guard package](../geometry/guard/) includes the Design ZIP, which includes Binary, then Packing and Hinges. Each nested copy matches the standalone download. Use the individual ZIPs for smaller downloads.

| Study | Guide | Download |
| --- | --- | --- |
| [The information in failed permutations](https://github.com/graviterra/mathematics/tree/main/preprints/ring-branching/2026-12-19-counts) | [Verification](https://github.com/graviterra/mathematics/tree/main/preprints/ring-branching/2026-12-19-counts/verification) | [ring-counts.zip](ring-counts.zip) |
| [When a contact map keeps a lost symmetry](https://github.com/graviterra/mathematics/blob/main/preprints/ring-branching/2026-12-19/docs/papers/ring-branching/survival.md) | [Verification](https://github.com/graviterra/mathematics/blob/main/preprints/ring-branching/2026-12-19/verification/README.md) | [ring-branching.zip](ring-branching.zip) |
| [Which tests certify closure throughout an interval?](../geometry/guard/) | [Replay](../geometry/guard/replay.md) | [universal-guard.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-guard.zip) |
| [Can every rational length test pass?](../geometry/design/) | [Replay](../geometry/design/replay.md) | [universal-design.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-design.zip) |
| [What can a complete E/Z table recover?](../geometry/binary/) | [Replay](../geometry/binary/replay.md) | [universal-binary.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-binary.zip) |
| [What changes when all fifteen sites need room?](../geometry/packing/) | [Replay](../geometry/packing/replay.md) | [universal-packing.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-packing.zip) |
| [How much room do six junctions need?](../geometry/hinges/) | [Replay](../geometry/hinges/replay.md) | [universal-hinges.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-hinges.zip) |
| [Can every triangle agree while chirality changes?](../geometry/modes/) | [Replay](../geometry/modes/replay.md) | [universal-modes.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-modes.zip) |
| [Can three distances identify a chair?](../geometry/noise/) | [Replay](../geometry/noise/replay.md) | [universal-noise.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-noise.zip) |
| [How much must one arm remember?](../geometry/orbits/) | [Replay](../geometry/orbits/replay.md) | [universal-orbits.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-orbits.zip) |
| [Can five turns force a collision?](../geometry/cages/) | [Replay](../geometry/cages/replay.md) | [cage-proofs.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/cage-proofs.zip) |
| [Can all rings share one geometry?](../geometry/geometry/) | [Replay](../geometry/geometry/replay.md) | [universal-geometry.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-geometry.zip) |
| [When can a ring change shape?](../geometry/energy/) | [Replay](../geometry/energy/replay.md) | [universal-energy.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-energy.zip) |
| [Which distances can be maximized together?](../geometry/flip/) | [Replay](../geometry/flip/replay.md) | [universal-flip.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-flip.zip) |
| [Can a distant contact block a flip?](../geometry/contacts/) | [Replay](../geometry/contacts/replay.md) | [universal-contacts.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-contacts.zip) |
| [When do five sites suffice?](../geometry/atlas/) | [Replay](../geometry/atlas/replay.md) | [universal-atlas.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-atlas.zip) |
| [What do three anchors determine?](../geometry/plane/) | [Replay](../geometry/plane/replay.md) | [universal-plane.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-plane.zip) |
| [Can every window have a unique match and still disagree?](../geometry/path/) | [Replay](../geometry/path/replay.md) | [universal-path.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-path.zip) |
| [What if the best error always ties?](../geometry/gauge/) | [Replay](../geometry/gauge/replay.md) | [universal-gauge.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-gauge.zip) |
| [What does three-dimensional space force?](../geometry/choice/) | [Replay](../geometry/choice/replay.md) | [universal-choice.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/universal-choice.zip) |

### Finding a proof named in source comments

The source files keep their verified bytes. Use this key for references to the authors’ working filenames.

| Reference in a source file | Where to read it |
| --- | --- |
| `cages-replay.md` | `README.md` in [ring-theorems.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-theorems.zip) |
| `nine-replay.md` and `nine-groups.tex` | `README.md` and `note-source/nine-groups.tex` in [nine.zip](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/nine.zip) |
| `pascal-bridges.md` | [Pascal and colleagues’ coordinate studies](../../papers/pascal-bridges.md) |
| `one-decoder.pdf` | [One binary decoder, every rank gap](../one-decoder.pdf) |

## Overlapping rings, sign equations and lattice geometry

| Study and PDF | Download | Guide |
| --- | --- | --- |
| [When every small set of ring orientations fits](../cages-note.pdf) | [ZIP · 253 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-theorems.zip) | `README.md` and `turns.html` |
| [When every ring closes but the molecule cannot](../overlap-note.pdf) | [ZIP · 173 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-overlap.zip) | `README.md` and `overlap.html` |
| [One binary decoder, every rank gap](../one-decoder.pdf) | [ZIP · 267 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/one-decoder.zip) | `README.md` and `swap.html` |
| [Missing lattice classes in ring sign systems](../seam-note.pdf) | [ZIP · 217 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seam.zip) | `README.md` |
| [What the observed signs cannot determine](../mate-note.pdf) | [ZIP · 189 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/mate.zip) | `README.md` |
| [How many hidden signs does a parity test need?](../centers-note.pdf) | [ZIP · 253 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/centers.zip) | `README.md` |
| [When 64 sign words give 92 solutions](../triples-note.pdf) | [ZIP · 148 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/triples.zip) | `README.md` |
| [A graph test for minimal sign equations](../lengths-note.pdf) and [What residues determine about integer points](../reslift-note.pdf) | [ZIP · 247 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/lengths.zip) | `README.md` |
| [What pairwise measurements can recover](../joint-note.pdf) | [ZIP · 269 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/joint.zip) | `README.md` |
| [Beyond three quarters of a binary cube](../nonnested-note.pdf) | [ZIP · 224 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/nonnested.zip) | `README.md` |
| [Ten sites and the ninth dimension](../sixth-note.pdf) | [ZIP · 459 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sixth.zip) | `README.md` |
| [Which groups occur in empty simplices?](../nine-note.pdf) | [ZIP · 233 KiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/nine.zip) | `README.md` |
| [One exceptional direction in six dimensions](https://github.com/graviterra/mathematics/tree/b3392719009b46dbf55cdea0d793389a5efc724a/preprints/zakharov/six-2026-12-18/) | [ZIP · 1.6 MiB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/zakharov-six.zip) | [README.md](https://github.com/graviterra/mathematics/blob/b3392719009b46dbf55cdea0d793389a5efc724a/preprints/zakharov/six-2026-12-18/README.md#reproduction) |

## Sign systems

| Study and PDF | Download | Guide |
| --- | --- | --- |
| [Why six witnesses suffice](../rankseven-note.pdf) | [ZIP · 224 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/rankseven.zip) | `README.md` and `probe-plans.md` |
| [When a progression forces a binary counter](../monophase-note.pdf) | [ZIP · 231 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/monophase.zip) | `README.md` |
| [Why six failures need seven hidden bits](../sixcircuit-note.pdf) | [ZIP · 118 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sixcircuit.zip) | `README.md` |
| [When two parity patterns need seven hidden bits](../phasecover-note.pdf) | [ZIP · 171 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/phasecover.zip) | `README.md` |
| [What half the readings determine](../halfcover-note.pdf) | [ZIP · 157 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/halfcover.zip) | `README.md` |
| [When half the readings suffice](../tennext-note.pdf) | [ZIP · 181 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/tennext.zip) | `README.md` |
| [A relation forced by real sign equations](../fibers-note.pdf) | [ZIP · 185 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/fibers.zip) | `README.md` |
| [When six solutions suffice](../individual-note.pdf) | [ZIP · 225 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/individual.zip) | `README.md` |
| [When every internal sign is free](../collapse-note.pdf) | [ZIP · 189 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/collapse.zip) | `README.md` |
| [A finite bound for the last internal sign](../influence-note.pdf) | [ZIP · 185 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/influence.zip) | `README.md` |
| [Reciprocity in ring signings](../singleton-note.pdf) | [ZIP · 201 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/reciprocity.zip) | `README.md` |
| [Which signs inside a path can matter?](../spectrum-note.pdf) | [ZIP · 310 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/path-sign.zip) | `README.md` |

## Geometry

| Study and PDF | Download | Guide |
| --- | --- | --- |
| [One sign shared by three sites forces odd parity](../port-note.pdf) and [the 256 tables](../../papers/three-sign-tables.md) | [ZIP · 4.10 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-sign.zip) | `README.md` |
| [When every proper piece preserves parity](../join-note.pdf) | [ZIP · 3.46 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/join-parity.zip) | `README.md` |
| [Two bits across a ring cut](../two-bit-note.pdf) and [Which hidden signs must change together?](../mixed-note.pdf) | [ZIP · 2.72 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/mixed-closure.zip) | `README.md` |
| [How a six-row failure spreads through a ring](../paired-note.pdf) | [ZIP · 1.85 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/paired-sextet.zip) | `README.md` |
| [The same ring readings without shared signs](../seven-note.pdf) | [ZIP · 1.26 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/cut-compression.zip) | `README.md` |
| [Seven readings, fourteen signs and six witnesses](../columns-note.pdf) | [ZIP · 262 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/seven-columns.zip) | `README.md` |
| [Replacing part of a ring by its exact covers](../rigid-note.pdf) | [ZIP · 1.94 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/rigid-signs.zip) | `README.md` |
| [Four reports cancel. One site stands out.](../quartets-note.pdf) | [ZIP · 81 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-quartets.zip) | `README.md` |
| [The algebra of four-point sums and hidden signs in rings](../algebra-note.pdf) | [ZIP · 1.43 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/algebra-rings.zip) | `README.md` |
| [Sharp four-point bounds and the hidden signs of rings](../limit-note.pdf) | [ZIP · 816 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/dillon-limit.zip) | `README.md` |
| [Four-point sums and the uniqueness of ring lifts](../unique-note.pdf) | [ZIP · 357 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/unique-sections.zip) | `README.md` |
| [Eight questions for 161 depth assignments](../readings-note.pdf) | [ZIP · 72 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/depth-readings.zip) | `README.md` |
| [Parity on the original ring](../direct-note.pdf) | [ZIP · 2.3 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-sections.zip) | `README.md` |
| [Which parity checks survive ring closure?](../full-note.pdf) | [ZIP · 2.3 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-shadow.zip) | `README.md` |
| [When parity forgets ring closure](../entropy-note.pdf) | [ZIP · 2.3 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/direct-entropy.zip) | `README.md` |
| [One flexible choice saves six readings](../last-note.pdf) | [ZIP · 43 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/last-reading.zip) | `README.md` |
| [How complex must the hidden signs be?](../walsh-note.pdf) | [ZIP · 3.4 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/two-sign-extension.zip) | `README.md` |
| [What a second sign can encode](../sparse-note.pdf) | [ZIP · 2.6 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sparse-frontier.zip) | `README.md` |
| [When eight readings tell us more than 21](../window-note.pdf) | [ZIP · 1.6 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-windows.zip) | `README.md` |
| [How many sites does a parity rule need?](../span-note.pdf) | [ZIP · 5.0 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/affine-span.zip) | `README.md` |
| [Perfect codes on a single ring](../flow-note.pdf) | [ZIP · 37.5 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/flow-closure.zip) | `README.md` |
| [What can one ring closure enforce?](../code-note.pdf) | [ZIP · 462 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/contact-code.zip) | `README.md` |
| [What a distance says about stereochemistry](../atom-note.pdf) · [Worked example](../adaptive-note.pdf) | [ZIP · 1.1 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/atom-distances.zip) | `README.md` |
| [What can one view of a ring determine?](../view-note.pdf) | [ZIP · 486 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/all-views.zip) | `README.md` |
| [Three methylenes and the stereochemistry of a whole ring](../mix-note.pdf) | [ZIP · 2.5 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/common-parity.zip) | `README.md` |
| [One drawing, sixty-three E/Z words](../lift-note.pdf) | [ZIP · 1.8 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/metric-lift.zip) | `README.md` |
| [Three notes, four configurations](../orient-note.pdf) | [ZIP · 621 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/oriented-fiber.zip) | `README.md` |
| [How many ring shapes do 256 configurations need?](../flex-note.pdf) | [ZIP · 849 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-flex.zip) | `README.md` |
| [Exact staggering and the two missing configurations](../diamond-note.pdf) | [ZIP · 1.1 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/diamond-transport.zip) | `README.md` |
| [When two rings have the same triangles](../fiber-note.pdf) | [ZIP · 1.4 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/shape-fiber.zip) | `README.md` |
| [Signed bends and mirror motion](../puckering-note.pdf) | [ZIP · 154 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/puckering-evidence.zip) | `START-HERE.md` |
| [Shared ring junctions and configuration spaces](../shared-junctions-note.pdf) | [ZIP · 428 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/shared-junctions.zip) | `START-HERE.md` |

## Symmetry

| Study and PDF | Download | Guide |
| --- | --- | --- |
| [Seven sites for a mirror, eight for a pair](../intrinsic-signs-note.pdf) · [The hardest pair of branched ligands](../intrinsic-forks-note.pdf) | [ZIP · 323 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/intrinsic-signs.zip) | `README.md` |
| [Counting exact covers with one atom map](../twin-branches-note.pdf) | [ZIP · 370 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/twin-branches.zip) | `README.md` |
| [Which atom maps matter in a population?](../finite-actions-note.pdf) | [ZIP · 778 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/finite-actions.zip) | `README.md` |
| [Joint orientation from a marked carbon ring](../ternary-rings-note.pdf) | [ZIP · 18.4 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ternary-rings.zip) | `README.md` |
| [Exact cover in a carbon skeleton](../composite-rings-note.pdf) | [ZIP · 382 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/composite-rings.zip) | `README.md` |
| [Exact cover when every site can move](../moving-sites-note.pdf) | [ZIP · 532 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/moving-sites.zip) | `README.md` |

## Populations

| Study and PDF | Download | Guide |
| --- | --- | --- |
| [How many observations must share one atom map?](../dihedral-populations-note.pdf) | [ZIP · 266 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/dihedral-populations.zip) | `README.md` |
| [Which E/Z assignments can one ring record encode?](../tetrahedral-tethers-note.pdf) · [Two binary tethers encode triene parity](../triene-observation-design-note.pdf) | [ZIP · 1.1 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/tetrahedral-tethers.zip) | `README.md` |
| [Measuring distances on the same molecule](../stereo-populations-note.pdf) | [ZIP · 222 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/stereo-population.zip) | `README.md` |
| [What a stereochemical observation preserves](../coordination-observation-note.pdf) | [ZIP · 364 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/coordination-observations.zip) | `README.md` |
| [Can a chemical record retain a joint E/Z constraint?](../common-realization-note.pdf) | [ZIP · 140 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/triene-round-trip.zip) | `README.md` |
| [Reading alkene stereochemistry from ring closure](../projected-alkene-note.pdf) | [ZIP · 70 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/projected-alkenes.zip) | `README.md` |
| [When one record describes every compatible ring](../polyene-symmetry-depth-note.pdf) | [ZIP · 159 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/polyene-symmetry-depth.zip) | `README.md` |

## Registration

| Study and PDF | Download | Guide |
| --- | --- | --- |
| [Which features distinguish two cyclic records?](../cyclic-registration-note.pdf) | [ZIP · 96 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/ring-registration.zip) | `README.md` |
| [How far must a joint reading extend?](../registration-distance-note.pdf) | [ZIP · 70 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/registration-distance.zip) | `README.md` |
| [One atom correspondence for coupled stereogenic units](../common-frame-transport-note.pdf) | [ZIP · 207 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/common-frame-transport.zip) | `README.md` |
| [Which branched glycans match their mirror?](../glycan-mirror.pdf) | [ZIP · 83 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/glycan-mirror.zip) | `README.md` |
| [Naming cyclic sugars from their graphs](../cyclic-glucan-names.pdf) | [ZIP · 301 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/cyclic-glucan-names.zip) | `README.md` |

## Isotopes

| Study and PDF | Download | Guide |
| --- | --- | --- |
| [How many isotope patterns make a cubane model chiral?](../cubane-isotope-chirality-note.pdf) | [ZIP · 158 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/cubane-chirality.zip) | `README.md` |
| [A cycle in isotope priority](../isotope-priority-note.pdf) | [ZIP · 305 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/isotope-priority-cycle.zip) | `START-HERE.md` |
| [Ligand priority in labelled carbon cages](../isotope-cage-note.pdf) | [ZIP · 605 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/isotope-cages.zip) | `START-HERE.md` |
| [One isotope reverses a pentaprismane descriptor](../prism-mass-note.pdf) | [ZIP · 158 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/prism-masses.zip) | `START-HERE.md` |
| [Carbon and hydrogen labels together](../joint-isotope-note.pdf) | [ZIP · 217 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/joint-isotopes.zip) | `START-HERE.md` |
| [Isotope transfer at Rule 4a, tetrahedral examples](../late-isotope-note.pdf) | [ZIP · 323 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/late-isotope-transfer.zip) | `START-HERE.md` |
| [Isotope transfer at Rule 4a, ring alkene controls](../late-isotope-note.pdf) | [ZIP · 180 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/endocyclic-rule4a.zip) | `START-HERE.md` |

## Priority

| Study and PDF | Download | Guide |
| --- | --- | --- |
| [Fresh comparisons at both alkene ends](../first-return-correction-note.pdf) | [ZIP · 264 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/fresh-alkene-correction.zip) | `README.md` |
| [When equivalent sites receive different letters](../alkene-orbit-note.pdf) | [ZIP · 2.8 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/alkene-orbit.zip) | `README.md` |
| [When symmetry rules out a reported E/Z assignment](../programmable-ring-priorities-note.pdf) | [ZIP · 172 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/programmed-ring-returns.zip) | `README.md` |
| [How auxiliary order changes a ring alkene descriptor](../unmarked-fork-note.pdf) | [ZIP · 1.0 MB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/unmarked-rule4a.zip) | `START-HERE.md` |
| [Two ordinary chiral units against one](../three-child-rule4a-note.pdf) | [ZIP · 301 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/three-child-rule4a.zip) | `START-HERE.md` |
| [Identical child labels, opposite assignments](../tied-child-rule4a-note.pdf) | [ZIP · 687 KB](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/tied-child-rule4a.zip) | `START-HERE.md` |
