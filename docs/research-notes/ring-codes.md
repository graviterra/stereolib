# Can a ring correct a copying error?

[**Try the interactive decoder**](https://www.graviterra.org/stereolib#sl-repair) · [Perfect codes on a single ring (PDF)](flow-note.pdf) · [What can one ring closure enforce? (PDF)](code-note.pdf)

A flat drawing tells you where the atoms are on the page. Their heights are missing. Suppose you also know the lengths and angles of the bonds. You can lift some parts of the drawing in more than one way. Follow the bonds around the ring and the heights must add up to zero change when you return to the start.

That last requirement can catch mistakes. In one ideal ring, the 23 double bonds can each carry an E or Z label. Pick any seven positions and all 128 combinations are possible. Yet only **4,096 of the 8,388,608 complete strings** can come from the drawing. The set of allowed strings is a binary Golay code. These strings count assignments to numbered positions. More than one spatial structure can give the same string.

## Find the three changes

Number the double bonds from 0 to 22 in traversal order. Each line lists the sites marked E. Every other site is Z.

| Record | E sites |
| --- | --- |
| Copied | 1, **4**, 5, 6, 7, 9, 11, **18** |
| Closest allowed | **0**, 1, 5, 6, 7, 9, 11 |

The [closest assignment](../papers/data/flow-closure/examples/23-repair.json) changes 0, 4 and 18. Any two allowed assignments differ in at least seven places. A report within three changes of one must therefore be at least four changes from every other. The 4,096 sets of reports within three changes each contain 2,048 strings. Together they cover every possible report exactly once.

**When is it safe to call that a correction?** You need the right drawing, the same numbering and a reason to believe at most three letters were copied incorrectly. If more letters changed, the nearest assignment may be the wrong one.

## What happens when one more letter is supplied?

Try the companion 24-site drawing with Z appended to the copied string. The drawing changes too. The [six closest assignments](../papers/data/flow-closure/examples/24-repair.json) each differ from the report in four places.

| Candidate | Positions to change | Candidate | Positions to change |
| --- | --- | --- | --- |
| 1 | 0, 4, 18, 23 | 4 | 5, 9, 12, 16 |
| 2 | 1, 2, 6, 19 | 5 | 7, 11, 13, 22 |
| 3 | 3, 10, 15, 21 | 6 | 8, 14, 17, 20 |

Each site appears exactly once. For example, if an independent check establishes that site 6 was copied incorrectly, only candidate 2 remains among the nearest assignments. With reliable answers about whether one or two sites contain an odd number of mistakes, up to three successive questions distinguish the six. This assumes that one of the nearest answers is right.

## Try the three designs

| Fixed drawing | Allowed assignments | Minimum difference | Guaranteed correction | Assignments replayed in 3D |
| --- | ---: | ---: | ---: | ---: |
| [23 sites](../papers/data/flow-closure/examples/23-projection.json) | 4,096 | 7 | 3 errors | 4,096 |
| [24 sites](../papers/data/flow-closure/examples/24-projection.json) | 4,096 | 8 | 3 errors | 4,096 |
| [31 sites](../papers/data/flow-closure/examples/31-projection.json) | 67,108,864 | 3 | 1 error | 312 |

The 31-site drawing uses a Hamming code. Each of its 31 positions has a different nonzero five-bit number. Combine the numbers at the E sites by exclusive OR. The result is zero for an allowed assignment. A single error gives the number of the changed position.

From the repository root, use Python 3.12 with assertions enabled.

```sh
d=docs/papers/data/flow-closure/examples
word=ZEZZEEEEZEZEZZZZZZEZZZZ
python3 -B tools/ring_word_repair.py "$word" --projection "$d/23-projection.json"
python3 -B tools/ring_word_repair.py "${word}Z" --projection "$d/24-projection.json"
python3 -B validation/ring-chronology/check_ring_word_repair.py --examples "$d"
```

The [reader](../../tools/ring_word_repair.py) checks a supplied projection against its registered digest. The [verification report](../papers/data/flow-closure/reports/repairs.json) covers all 6,176 error syndromes and 15,031 nearest repairs across the three designs. Each repair has a sign assignment that satisfies the ring equation. The [geometry replay](../papers/data/flow-closure/reports/projections.json) uses separate interval calculations and coordinate tests. The projected carbon positions use error bounds of 10⁻³⁵ Å for the two Golay examples and 10⁻³⁰ Å for the Hamming example. These are mathematical inputs. No experimental precision or chemical stability is implied.

## What can pairwise checks miss?

Start smaller. Two projections of an 84-carbon ring have seven double bonds each. In either drawing every pair of sites allows EE, EZ, ZE and ZZ. A test that sees only those pairs would accept all 128 strings. The [first projection](../papers/data/contact-code/examples/fano/simplex-projection.json) permits only [eight](../papers/data/contact-code/examples/fano/simplex-words.json). The [second](../papers/data/contact-code/examples/fano/hamming-projection.json) permits [sixteen](../papers/data/contact-code/examples/fano/hamming-words.json). In these files 0 means Z and 1 means E.

Even with arbitrarily many hidden binary switches subject to restrictions on one or two switches at a time, reading each letter as the parity of at most two switches cannot reproduce either table. Three suffice. The [certificate](../papers/data/contact-code/examples/fano/fano.json) and [finite search](../../tools/contact_codes.py) address that particular class of models.

## An impossible report

**Can every three-site test pass when no full solution exists?** In the [64-site drawing](../papers/data/affine-span/examples/virtual/64-projection.json), report E at positions 0 and 1, and Z everywhere else. As in the decoder, numbering begins at zero. For each of the 41,664 triples of positions, at least one of the [128 allowed assignments](../papers/data/affine-span/examples/virtual/lifts.json) matches those three letters. Different triples can use different assignments.

Now read positions **0, 2, 5 and 9** together. These four sites always carry an even number of E letters. The report reads E, Z, Z, Z there. Hide any one of the four and 16 complete assignments match the other three. Keep all four and the count drops to zero. [Try hiding a letter](https://www.graviterra.org/stereolib#sl-four).

To check this directly, run the following Python from the repository root with assertions enabled.

```python
import json
from itertools import combinations
from pathlib import Path

path = Path("docs/papers/data/affine-span/examples/virtual/lifts.json")
words = list(json.loads(path.read_text()))
report = "EE" + "Z" * 62
assert len(words) == 128 and report not in words

def matches(sites):
    return sum(all(word[i] == report[i] for i in sites) for word in words)

assert all(matches(t) for t in combinations(range(64), 3))
four = (0, 2, 5, 9)
assert all(matches(t) == 16 for t in combinations(four, 3))
assert matches(four) == 0
assert all(sum(word[i] == "E" for i in four) % 2 == 0 for word in words)
```

### How many sites does a check need?

Seven independent bits determine the 64 letters. This requires 57 independent parity checks. Three-letter tests supply only 46. They leave **262,144** reports, of which **128** fit the drawing. The [study](span-note.pdf) shows how to use three temporary variables to supply the missing constraints and then remove those variables. All 64 sites remain and no extra double bonds are needed. The coordinate replay covers [every assignment](../papers/data/affine-span/reports/virtual.json).

The [other example in this study](../papers/data/affine-span/reports/feedback.json) has 23 sites. It allows 256 reports and every pair of sites admits all four letter combinations. The 23-site **Golay drawing** in the decoder has a different projection and 4,096 reports. Matching a length alone cannot identify a drawing.

The general result concerns tables specified by parity equations. Express each site as a sum of selected independent bits modulo two, possibly inverting the result. Call each selection a label. When at least half of all labels occur, counting the empty selection once, the written construction realizes the table with exactly the requested sites. Whether every such table admits this construction without additional sites remains open. The note treats the global induction, finite geometry inputs and Fourier estimates separately from the Lean proofs.

## What Lean verifies

The pairwise and perfect-code notes contain written geometric and combinatorial arguments. The broader construction covers every binary affine perfect code of length at least two and every nonempty binary affine table on two through thirteen positions. An affine table is a set of patterns specified by parity equations. The construction uses exactly the specified number of double bonds. The [finite certificates](../papers/data/flow-closure/reports/rank-six.json), geometric reduction and classification of perfect codes contribute separately.

The following 27 modules contain 172 `assert_kernel_only` checks. The replay packages include the matching logs and source hashes. No general chemical naming or synthesis claim follows from these results.

### [Perfect codes on a single ring](flow-note.pdf)

| Lean module | Checks | Scope |
| --- | ---: | --- |
| [ContactFlow](../../TetraStereo/Combinatorics/ContactFlow.lean) | 8 | A signing with prescribed net outflows exists exactly under degree parity and the cut inequalities. |
| [ContactReserve](../../TetraStereo/Combinatorics/ContactReserve.lean) | 7 | Numerical cut bounds and orientation given the crossing estimates and demands. |
| [ContactSix](../../TetraStereo/Combinatorics/ContactSix.lean) | 7 | The two reduced six-check cases, given the available edges and parity. |
| [ContactPath](../../TetraStereo/Combinatorics/ContactPath.lean) | 2 | The finite path argument for seven rows and at most twelve ordinary columns. |
| [ContactInterval](../../TetraStereo/Combinatorics/ContactInterval.lean) | 5 | An invertible path transformation for arbitrarily many rows, assuming the interval and sink conditions. |
| [ContactRounding](../../TetraStereo/Combinatorics/ContactRounding.lean) | 8 | The extremal Bernoulli reduction at fixed parameter sum. |
| [ContactExchange](../../TetraStereo/Combinatorics/ContactExchange.lean) | 5 | A basic-point exchange under the centering, count and spanning hypotheses. |
| [ContactSaturation](../../TetraStereo/Combinatorics/ContactSaturation.lean) | 9 | Equality in a covering bound and the implications for centred points and perfect partitions, given the tail hypotheses. |
| [ContactPerfect](../../TetraStereo/Combinatorics/ContactPerfect.lean) | 8 | Odd weighted scores and sharpness under the distance and covering assumptions. |
| [ContactRepairs](../../TetraStereo/Combinatorics/ContactRepairs.lean) | 5 | Puncturing, nearest-error partitions and the six tetrads from size and distance, without linearity. |

### [What can one ring closure enforce?](code-note.pdf)

| Lean module | Checks | Scope |
| --- | ---: | --- |
| [ContactMajority](../../TetraStereo/Combinatorics/ContactMajority.lean) | 8 | Pair projections, majority closure, isolated group flips and fixed observations |
| [ContactHull](../../TetraStereo/Combinatorics/ContactHull.lean) | 9 | Affine equations on admissible reports and independently flipped groups |
| [ContactLift](../../TetraStereo/Combinatorics/ContactLift.lean) | 12 | Finite recognition via one chosen lift per word, including zero slots |
| [ContactSimplex](../../TetraStereo/Combinatorics/ContactSimplex.lean) | 4 | Lower bound for all nonzero linear forms with pairwise restrictions |
| [ContactEuler](../../TetraStereo/Combinatorics/ContactEuler.lean) | 7 | Balanced signs, even degrees and affine vertex parity |
| [ContactSelector](../../TetraStereo/Combinatorics/ContactSelector.lean) | 9 | Sign selection for a binary design with the stated row, column and overlap counts |
| [ContactCut](../../TetraStereo/Combinatorics/ContactCut.lean) | 10 | Injectivity across a split, parity capacity and the syndrome precision bound |

### [How many sites does a parity rule need?](span-note.pdf)

| Lean module | Checks | Scope |
| --- | ---: | --- |
| [ContactSpan](../../TetraStereo/Combinatorics/ContactSpan.lean) | 4 | One functional, selection of lifts and integer coefficients preserving finite zero patterns |
| [ContactXor](../../TetraStereo/Combinatorics/ContactXor.lean) | 8 | Signed parity rows, disjoint balancing, Hall representatives and sparse checks |
| [ContactDense](../../TetraStereo/Combinatorics/ContactDense.lean) | 4 | Unique additive extension from equal pair sums above half |
| [ContactCells](../../TetraStereo/Combinatorics/ContactCells.lean) | 4 | Four shifts and extension from the populated quotient cells under propagation hypotheses |
| [ContactTetrad](../../TetraStereo/Combinatorics/ContactTetrad.lean) | 5 | Four-point obstruction, cell capacity and same-side failures |
| [ContactWalk](../../TetraStereo/Combinatorics/ContactWalk.lean) | 4 | Independent directions, increment checks and load at most four |
| [ContactVirtual](../../TetraStereo/Combinatorics/ContactVirtual.lean) | 5 | Elimination of labels defined by physical sites and realization of the projected support |
| [ContactBridge](../../TetraStereo/Combinatorics/ContactBridge.lean) | 5 | Propagation to the exceptional disconnected fibre and additive lifting given the quotient data |
| [ContactSection](../../TetraStereo/Combinatorics/ContactSection.lean) | 4 | Uniform evaluation and linear sections avoiding fewer forbidden pairs than the kernel size |
| [ContactTriangular](../../TetraStereo/Combinatorics/ContactTriangular.lean) | 6 | Successive virtual substitutions and projected support under a strict level order |

[**Parity rule package**](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/affine-span.zip) · [**Perfect-code package**](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/flow-closure.zip) · [**Pairwise contact package**](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/contact-code.zip) · [Full project status](../../RING_STATUS.md)
