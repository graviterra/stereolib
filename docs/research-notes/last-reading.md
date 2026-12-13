# One flexible choice saves six readings

[**Try the experiment**](https://www.graviterra.org/stereolib#sl-last) · [Illustrated proof](last-note.pdf) · [Independent checker](../../validation/ring-chronology/check_last_reading.py) · [Exact results](../papers/data/last-reading/recovery.json) · [Replay ZIP](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/last-reading.zip)

Imagine a partial report for a ring with 32 indexed double bonds. Each reading gives one letter, E or Z. The full report fits at least one of two specified projections. You know the site numbers and the direction around the ring, but the source drawing is missing. **How many letters guarantee recovery of the complete report?**

| Reading strategy | Minimum worst-case cost |
| --- | ---: |
| Choose all sites before seeing any letters | 16 |
| Choose nine in advance and let their answers determine one final site | 10 |
| Let every question depend on previous answers | 10 |

The two drawings use the same 384-carbon ring constitution in an ideal geometric model. A reading is exact. The aim is to recover the 32 letters. A report can describe more than one shape and can fit both drawings. This is a finite comparison with a mathematical proof. The bounds in this note have not been formalized in Lean.

## The rule you can use

Read **4, 7, 10, 13, 16, 19, 22, 25, 28**. Count sites from zero. Look up the matching row in each drawing. If they disagree, read the lowest numbered site where they differ.

| Nine letters | A | B | What to do |
| --- | --- | --- | --- |
| EEZZEZZZZ | E at 12 | Z at 12 | Read site 12 |
| EEZZEEZZZ | Z at 3 | E at 3 | Read site 3 |
| EEZZEZZZE | No match | One match | Stop after nine |
| ZZZZZZZZZ | All Z | All Z | Stop after nine |

The first two examples differ only at site 19 among the nine readings. In the second example both candidates have E at site 12. Measuring it would settle nothing.

Each possible nine-letter answer has exactly one match in B and at most one in A. Of the 512 answers, 256 match only B, two identify the same report in both and 254 leave two distinct reports. Reading the first difference resolves every tie.

## Why the bounds are sharp

The two lists contain 256 and 512 reports. Their only shared reports are all E and all Z, giving **766 distinct reports**. A binary decision tree of depth nine has at most 512 leaves. Even a fully adaptive strategy therefore needs ten answers in the worst case.

For the fixed strategy, write Z as 0 and E as 1. The generator rows span binary linear spaces A and B of dimensions 8 and 9. Their intersection has dimension 1. Their sum has dimension 16. Its 65,536 vectors are exactly the bitwise differences between an A row and a B row.

A fixed set of sites identifies a report in the union precisely when the only vector in this sum that vanishes at every selected site is zero. A nonzero invisible vector is the difference of two distinct reports with identical readings. Conversely every pairwise difference belongs to the sum, including differences within one list. Restricting a 16-dimensional binary space to 15 coordinates always leaves a nonzero invisible vector. The nine sites above plus **0, 1, 2, 3, 5, 9, 12** distinguish all 766 reports. These seven are exactly the possible final choices under the rule.

The fixed-panel argument works for any two binary linear spaces. The particular nine-site choice uses the two registered lists. Changing the alignment or allowing reading errors changes the problem.

## How to check the inputs

**Drawing A** is the [dictionary construction](sparse-note.pdf). The [reading-window proof](ring-windows.md) gives the 24 independent binary checks and the 256 witnesses. The checker verifies these directly from the integer equation and signs.

**Drawing B** is the [paired construction](walsh-note.pdf). The 32 labels come from 36 ways to pair one of six binary vectors with one of another six, taking their bitwise exclusive OR. Four labels occur twice. The nine input bits give 512 reports. Every set of three sites allows all eight patterns, each with 64 completions. The same local test gives 32 completions per pattern in A. The checker runs all 4,960 triples on each list.

### Independent exclusion of extra reports in B

The [packed equation](../papers/data/two-sign-extension/examples/paired/compiled.json) is a weighted sum of 64 signs. The first weight position is 1. Multiply successively by the supplied bases to obtain the remaining positions. Each of the 52 positions matches the absolute coefficient of exactly one sign. That leaves 12 free signs.

The checker uses the supplied [signings](../papers/data/two-sign-extension/examples/paired/lifts.json) to find an integer linear form for each dependent sign in terms of those 12. It solves a small linear system with exact fractions. The following tests certify the forms independently of how they were found.

1. Substituting the forms into the weighted sum gives the zero linear form. Consequently the original sum is exactly the sum of each dependent coefficient times the difference between its sign and its proposed form.
2. For each position with base b, one plus the sum of the absolute coefficients of its form equals 2(b − 1). Its difference is even, since each sign is odd. The half-difference is strictly between −b and b.
3. Divide the equation by two. Reduction modulo the first base forces the first half-difference to vanish. Divide by that base and repeat. Thus every dependent sign must equal its proposed form.

Of the 4,096 choices for the 12 free signs, 1,024 give only signs throughout. They read exactly 512 reports, each twice. This upper bound uses the integer equation. The coordinate models separately demonstrate realizations in the stated geometry.

### Replay

Run from the public checkout with Python 3.10 or later and assertions enabled.

```sh
python3 -B validation/ring-chronology/check_last_reading.py \
  --cube docs/papers/data/sparse-frontier/examples/cube \
  --paired docs/papers/data/two-sign-extension/examples/paired
```

The [two-page note](last-note.pdf) and its [small replay](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/last-reading.zip) include the calculation. The larger studies supply the coordinate files for [A](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/sparse-frontier.zip) and [B](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/two-sign-extension.zip). The geometry assumes extraordinary coordinate precision. Neither the stability of these structures nor universal chemical completeness follows from the reading counts.
