# Which parity checks survive ring closure?

[**Try the eight letters**](https://www.graviterra.org/stereolib#sl-parity) · [Full study](full-note.pdf) · [Replay ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-shadow.zip) · [Verification status](../../RING_STATUS.md#which-parity-checks-survive-ring-closure)

Two flat drawings of the same 96-carbon ring use different depths for their bonds. Each has eight double bonds, with one E or Z per site. Both drawings allow precisely the strings with an even number of E letters in the first four positions. The other four positions can vary freely. That gives 8 × 16 = **128 strings**.

A shortcut based on even and odd sums accepts exactly those 128 strings on drawing A. On drawing B it accepts **all 256**. The valid letters on their own cannot tell you whether this shortcut will work.

## Try the counterexample

Start at site 1 on the left. The switch at site 3 changes the result. The switch at site 8 only moves the selection across the row.

| Letters | E count in first four | Can either ring close? | Shortcut on A | Shortcut on B |
| --- | ---: | --- | --- | --- |
| `EEZEZZEE` | 3 | No | Reject | Accept |
| `EEEEZZEE` | 4 | Yes, both | Accept | Accept |
| `EEEEZZEZ` | 4 | Yes, both | Accept | Accept |

## Check the answer independently

Each bond has a pair of signs. Equal signs give Z, opposite signs give E. Multiply each sign by its coefficient and add all 16 products. A zero sum means the net change in height vanishes in this model. The [first drawing](../papers/data/full-shadow/examples/exact/compiled.json) and [second drawing](../papers/data/full-shadow/examples/full/compiled.json) supply the coefficients.

For a given string, choose the first sign in each pair. The letters then fix the eight remaining signs. The interactive calculation checks the 256 choices, finding either no solution or two solutions related by reversing every sign. The [Python replay](../../validation/ring-chronology/check_full_shadow_projection.py) starts with all 65,536 sign assignments on each drawing. It checks the original equations and the single weighted sum separately.

The shortcut takes the real span of all the sign solutions, keeps its integer points and adds each pair modulo two. In these examples the all-Z string is allowed, so the resulting bits can be read directly as strings. An integer coordinate can be 2 or 3. A depth sign can only be +1 or −1.

On B, the [integer point](../papers/data/full-shadow/reports/full.json) below gives the impossible string in the first row. For each pair, an odd sum gives E and an even sum gives Z.

```text
(2,1)  (1,2)  (2,2)  (1,2)  (2,0)  (2,0)  (3,0)  (1,0)
  E      E      Z      E      Z      Z      E      E
```

The 128 valid strings form a seven-dimensional binary subspace. Adding one independent string spans all eight dimensions. This explains the 128 false positives. [Another pair of drawings](entropy-note.pdf) shows the effect on 32 sites, with 8,160 false positives.

## What generalizes

Start with any nonempty table of allowed E/Z strings. We may add independent sites, with every completion permitted for each allowed string and no completion for any forbidden string. On the original sites the possible spaces of parity differences are exactly the binary subspaces that contain all actual differences and vanish on every constant site. Section 4 of the [study](full-note.pdf) gives the construction. The [compiler](../../tools/free_ring_closure.py) accepts a list of checks to preserve.

The classification uses added sites. The question of realizing every binary linear table directly on its original sites remains open. These are results about indexed drawings in an ideal geometry. They leave chemical stability and experimental accessibility open.

## Reproduce the comparison

Extract the [study ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-shadow.zip) and run these commands from its root with Python 3.12 and assertions enabled.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B validation/ring-chronology/check_full_shadow_projection.py --mode exact
python3 -B validation/ring-chronology/check_full_shadow_projection.py --mode full
```

The archive README gives the coordinate export and comparison commands for RDKit 2025.09.6 and 2026.09.3. It also identifies the four Lean modules and which parts of the argument their 33 checks cover.
