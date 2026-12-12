# Two ring populations that agree on every triple

[Research index](README.md) · [Mathematical note (PDF)](dihedral-populations-note.pdf) · [Coordinates and counts](../papers/data/dihedral-populations/chemistry/)

A ring has nine evenly spaced double bonds. Starting at any one of them and walking in either direction gives a nine-letter word such as **EEZEZZZZZ**. Each letter records the E/Z geometry at one site. A population gives a probability to each word.

Imagine drawing several molecules independently from one population, with replacement. You know which sites correspond across the draws, but the ring has no marked start or direction. That gives **18 ways to read the entire ordered sequence**. A pattern comprises the distinct sequences obtained by applying the same rotation or reversal to every draw. Its probability is the sum of their probabilities, counting each distinct sequence once.

![A sequence that separates the two populations on the fourth draw](../../assets/ring-populations.svg)

## Where the first difference appears

The two [plus](../papers/data/dihedral-populations/examples/plus.txt) and [minus](../papers/data/dihedral-populations/examples/minus.txt) models each give integer weights totalling 1,000 on 19 words. All 382 patterns of three draws have identical probabilities. Of the 7,241 patterns of four draws, 3,834 differ.

For example, take **EEZEZZZZZ** three times, followed by **EEZZZZZEZ**. After accounting for the common ring map, that pattern has probability **93,363 / 800,000,000** in the first model and **93,507 / 800,000,000** in the second. The difference is small but exact. [Counts for all four orders](../papers/data/dihedral-populations/chemistry/orders.tsv)

## How many draws suffice?

For any finite set on which the rotations and reversals of an n-site ring act, the written proof gives these sharp worst-case bounds. The reference population has rational weights. A competing population may have real weights. Equality of the complete joint probability tables at the stated order forces the populations to differ at most by one allowed map.

| Numbers of sites covered | Sufficient order | Example requiring that order |
| --- | ---: | --- |
| All sizes | **10** | [1,050 sites with a single E](../papers/data/dihedral-populations/examples/one-e-counts.tsv) |
| Odd sizes | **8** | [17,325 sites](../../validation/ring-chronology/check_dihedral_population.py) |
| Odd prime powers | **4** | The nine-site coordinate models above |

The bounds apply across each family. Individual sizes or restricted models can need less information. The observation is the **exact joint distribution**. Estimating it from experimental samples is a separate statistical problem.

The [written proof](dihedral-populations-note.pdf) decomposes the populations into rotation frequencies and asks when all the phase comparisons can use the same orientation. Rationality forces occupied frequencies to occur in complete classes of the same order. [DihedralPhase.lean](../../TetraStereo/Combinatorics/DihedralPhase.lean) checks conditional algebraic steps for resolving reflection. The complete reconstruction argument is a mathematical proof in the note. Its Fourier and arithmetic steps have not all been formalized in Lean.

## Same possible words, different probabilities

Two synthetic records of the same 108-carbon ring permit the same 16 indexed E/Z words. Here the positions are fixed, so two rotated words may count separately. For each record choose one setting independently from each group of atoms.

| Record | Settings | What happens with equal weights |
| --- | --- | --- |
| [Three groups of three](../papers/data/tetrahedral-tethers/arms-9-grid.cif) | 27 | Six words occur once, nine twice and one three times. |
| [Two groups of four](../papers/data/tetrahedral-tethers/arms-9-uniform.cif) | 16 | Every word occurs once. |

Can unequal weights rescue the first record? **No.** With at most three settings per independent group, at least one word has probability at most 1/27. The second record gives every word probability 1/16. The result assumes the specified independent choices and carbon-flank comparisons. The records are synthetic examples, and the independence assumption must be justified separately for experimental data.

[Construction and proof (PDF)](tetrahedral-tethers-note.pdf) · [Lean sampling lemma](../../TetraStereo/Combinatorics/TernarySampling.lean) · [Assembly solver](../../tools/stereo_assembly.py) · [All 255 nonempty three-site supports](../papers/data/tetrahedral-tethers/compiled/records.tsv)

## Reproduce the results

Run from the repository root with Python 3.12 and assertions enabled. The first block uses the standard library. Each comparison file has one E/Z word and a positive integer count per line. The tool normalizes each file separately.

```sh
d=docs/papers/data/dihedral-populations/examples
python3 tools/stereo_orbit_law.py "$d/plus.txt" "$d/minus.txt"
python3 tools/stereo_orbit_law.py "$d/one-e-a.txt" "$d/one-e-b.txt"
python3 validation/ring-chronology/check_dihedral_population.py
python3 validation/ring-chronology/check_stereo_assembly.py
```

Expect first differences at **4** and **10**. The population check also generates the odd-size witness and checks small comparisons against explicit enumeration. The assembly check compares all 255 nonempty three-site supports against independently computed minima.

For the coordinate and grid checks use Gemmi 0.7.4, RDKit 2025.09.6 and SymPy 1.14.0. These commands read the deposited models without rewriting them.

```sh
v=validation/ring-chronology
t=docs/papers/data/tetrahedral-tethers
python3 "$v/check_dihedral_grid.py"
python3 "$v/check_dihedral_ternary.py"
python3 "$v/check_dihedral_ring_cif.py" --read-dir docs/papers/data/dihedral-populations/chemistry
python3 "$v/check_independent_arm_cif.py" --read-dir "$t"
python3 "$v/check_compiled_polyenes.py" --read-dir "$t/compiled"
```

The ring replay covers 94 poses and 8,836 ordered comparisons under 18 carbon maps. The compiled records round-trip all 255 three-site supports and three larger controls. These tests verify the supplied instances. The proofs establish the general bounds under their stated assumptions.
