"""Check two 32-site equations and the exact cost of recovering a report.

Pure Python 3.10+. Pass --cube and --paired pointing at the two example
directories. The site order is fixed. No Lean or chemistry software runs.
"""

import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

from check_ring_windows import certify, rank

FIRST = tuple(range(4, 29, 3))
LAST = (0, 1, 2, 3, 5, 9, 12)


def bits(word):
    return sum((x == "E") << i for i, x in enumerate(word))


def report(signs):
    return "".join("ZE"[x != y] for x, y in zip(signs[::2], signs[1::2], strict=True))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def recover_forms(signings, free):
    """Guess integer forms from witnesses by solving a 12-column Gram system.

    The proof checks the resulting identity directly. Its validity does
    not require the samples to exhaust all solutions.
    """
    columns = list(zip(*signings, strict=True))
    matrix = [[Fraction(dot(columns[j], col)) for col in columns] for j in free]
    for i, j in enumerate(free):
        pivot = matrix[i][j]
        assert pivot
        matrix[i] = [x / pivot for x in matrix[i]]
        for k in range(len(free)):
            if k != i:
                scale = matrix[k][j]
                matrix[k] = [x - scale * y for x, y in zip(matrix[k], matrix[i])]
    assert all(x.denominator == 1 for row in matrix for x in row)
    return [tuple(map(int, col)) for col in zip(*matrix, strict=True)]


def paired_equation(root):
    """Enumerate all signings by certifying a mixed-radix elimination."""
    packed = json.loads((root / "compiled.json").read_text())
    lifts = json.loads((root / "lifts.json").read_text())
    coeffs = [x for pair in packed["coefficients"] for x in pair]
    assert len(coeffs) == 64 and all(type(x) is int for x in coeffs)
    rows = []
    for w, pairs in lifts.items():
        s = [x for pair in pairs for x in pair]
        assert len(s) == 64 and all(type(x) is int and abs(x) == 1 for x in s)
        assert report(s) == w and dot(coeffs, s) == 0
        rows.append(s)

    # Each place singles out the variable eliminated by that digit.
    place, eliminated = 1, []
    for base in packed["radices"]:
        assert base in (2, 3)
        (j,) = [i for i, a in enumerate(coeffs) if abs(a) == place]
        eliminated.append(j)
        place *= base
    free = sorted(set(range(64)) - set(eliminated))
    assert len(free) == 12 and len(eliminated) == 52
    forms = recover_forms(rows, free)
    for i, j in enumerate(free):
        assert forms[j] == tuple(int(k == i) for k in range(12))

    # The weighted sum of the proposed forms is identically zero.
    # Hence the packed equation is the sum of coeff[j] times
    # (sign[j] - form[j](free)) over eliminated j. Every such residual
    # is even, and its half is strictly smaller in magnitude than
    # the digit base. Taking remainders forces each residual to vanish.
    assert all(dot(coeffs, column) == 0 for column in zip(*forms, strict=True))
    for j, base in zip(eliminated, packed["radices"], strict=True):
        assert 1 + sum(map(abs, forms[j])) == 2 * (base - 1)

    found = Counter()
    for pins in product((-1, 1), repeat=12):
        signs = [dot(pin_form, pins) for pin_form in forms]
        if all(abs(x) == 1 for x in signs):
            assert dot(coeffs, signs) == 0
            found[report(signs)] += 1
    assert set(found) == set(lifts) and len(found) == 512
    assert set(found.values()) == {2}
    return set(found), {"free_arm_indices": free, "pin_assignments": 4096,
                        "valid_signings": sum(found.values()), "reports": len(found)}


def linear_table(folder, words):
    data = json.loads((folder / "generators.json").read_text())
    assert data["offset"] == "0" * 32
    gens = data["generators"]
    assert all(set(row) <= {"0", "1"} and len(row) == 32 for row in gens)
    basis = [int(row[::-1], 2) for row in gens]
    generated = {0}
    for row in basis:
        generated |= {x ^ row for x in generated}
    assert generated == {bits(w) for w in words}
    assert len(generated) == 1 << len(gens)
    return basis


def read(w, panel):
    return "".join(w[i] for i in panel)


def audit(a, b):
    """Check every local triple, nine-letter input and final choice."""
    all_words = a | b
    assert a & b == {"E" * 32, "Z" * 32}
    assert len(all_words) == 766
    triples = 0
    for sites in combinations(range(32), 3):
        for words in (a, b):
            histogram = Counter(read(w, sites) for w in words)
            assert len(histogram) == 8 and set(histogram.values()) == {len(words) // 8}
        triples += 1
    assert triples == 4960

    # All 16-bit differences must stay distinguishable from zero in
    # aggregate: the cross differences exhaust a rank-16 subspace.
    masks = [{bits(w) for w in words} for words in (a, b)]
    differences = {x ^ y for x in masks[0] for y in masks[1]}
    assert len(differences) == 65536 and rank(differences) == 16
    fixed = sorted(FIRST + LAST)
    assert len({read(w, fixed) for w in all_words}) == len(all_words)

    table = defaultdict(list)
    for words in (a, b):
        assert len({read(w, FIRST) for w in words}) == len(words)
        for w in words:
            table[read(w, FIRST)].append(w)
    assert len(table) == 512
    tally, examples = Counter(), {}
    for prefix, rows in sorted(table.items()):
        candidates = set(rows)
        if len(candidates) == 1:
            last = None
            tally["shared" if len(rows) == 2 else "one"] += 1
        else:
            assert len(rows) == 2
            last = next(i for i in range(32) if rows[0][i] != rows[1][i])
            assert last in LAST
            tally["two"] += 1
            tally[str(last)] += 1
            for w in candidates:
                assert [x for x in rows if x[last] == w[last]] == [w]
        if prefix in ("EEZZEZZZZ", "EEZZEEZZZ", "EEZZEZZZE", "ZZZZZZZZZ"):
            examples[prefix] = {"reports": rows, "next_site": last}
    assert tally["shared"] == 2 and tally["one"] == 256 and tally["two"] == 254
    assert examples["EEZZEZZZZ"]["next_site"] == 12
    other = examples["EEZZEEZZZ"]
    assert other["next_site"] == 3 and len({w[12] for w in other["reports"]}) == 1
    assert (len(all_words) - 1).bit_length() == len(FIRST) + 1 == 10
    return {"union": len(all_words), "common": sorted(a & b), "triples": triples,
            "distinct_cross_differences": len(differences), "fixed_panel": fixed,
            "first_nine": FIRST, "prefix_counts": tally, "examples": examples}


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cube", "paired"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    words, checks = certify(args.cube)
    a = set(words.values())
    b, stats = paired_equation(args.paired)
    assert rank(linear_table(args.cube, a) + linear_table(args.paired, b)) == 16
    print(json.dumps({"A": {"checks": len(checks), "reports": len(a)},
                      "B": stats, **audit(a, b)}, indent=2))


if __name__ == "__main__":
    main()
