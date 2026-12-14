"""Check first-denominator obstructions against direct parity and sign tests."""

import json
import sys
from itertools import product
from pathlib import Path
from random import Random

from check_seven_sections import CYCLE, FIRST, SECOND, pack, solve

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_branch_parity import Centers, OddHalf, branch_witness, centers, equation_at
from ring_join_parity import side
from ring_lift_recovery import reading


def require(condition):
    if not condition:
        raise AssertionError("Unexpected first-denominator certificate")


def even_words(n):
    return [i for i in range(1 << n) if i.bit_count() % 2 == 0]


def lift(n, x, g):
    return sum(
        ((3 * ((g >> i) & 1)) ^ (2 * ((x >> i) & 1))) << (2 * i) for i in range(n)
    )


def binary_rank(rows):
    basis = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in basis:
                basis[p] = x
                break
            x ^= basis[p]
    return len(basis)


def verify_odd(n, rows, cert):
    require(isinstance(cert, OddHalf))
    full = (1 << (2 * n)) - 1
    require(
        len(cert.rows) % 2 == 0 and len(cert.point) == 2 * n and sum(cert.point) % 2
    )
    data = set(rows)
    for r in cert.rows:
        require(r in data or (r ^ full) in data)
    for j, value in enumerate(cert.point):
        signs = [1 - 2 * (r >> j & 1) for r in cert.rows]
        require(sum(signs[0] - s for s in signs) == 4 * value)


def check(n, rows, brute=False):
    full = (1 << (2 * n)) - 1
    result = centers(n, rows)
    ref = rows[0]
    diffs = {r ^ ref for r in rows} | {full}
    rank = binary_rank(diffs)
    if brute:
        # A half obstruction is exactly a binary relation with odd
        # half-weight sum in switched coordinates.
        with_carry = [x | (((x.bit_count() // 2) & 1) << (2 * n)) for x in diffs]
        require((binary_rank(with_carry) > rank) == isinstance(result, OddHalf))
    if isinstance(result, OddHalf):
        verify_odd(n, rows, result)
        require(len(result.rows) <= 4 * (rank - n + 1))
        return None
    require(isinstance(result, Centers))
    require(len(result.directions) == 2 * n - 1 - rank)
    seen = {result.origin}
    for d in result.directions:
        seen |= {x ^ d for x in seen}
    require(len(seen) == 1 << len(result.directions))
    table = {reading(r, n): r for r in rows}

    def valid(coeff):
        require(len(coeff) == 2 * n and all(c % 2 for c in coeff))
        return all(
            sum(c * (1 - 2 * (r >> j & 1)) for j, c in enumerate(coeff)) % 8 == 0
            for r in rows
        )

    require(valid(result.equation))
    if brute:
        require(seen == {c for c in even_words(n) if valid(equation_at(n, table, c))})
    if n <= 3:
        # Independent enumeration of all 4^2n odd residues is equivalent
        # to +/-1 mod four and an optional overall offset of four.
        good = set()
        for w in product((-1, 1), repeat=2 * n):
            values = {
                sum(c * (1 - 2 * (r >> j & 1)) for j, c in enumerate(w)) % 8
                for r in rows
            }
            if len(values) == 1 and values <= {0, 4}:
                good.add(sum(int(w[2 * i] == w[2 * i + 1]) << i for i in range(n)))
        require(good == seen)
    return sorted(seen)


def tiny():
    counts = {}
    for n in (2, 3):
        passed = failed = 0
        for gs in product(range(0, 1 << n, 2), repeat=1 << (n - 1)):
            rows = [lift(n, x, g) for x, g in zip(even_words(n), gs, strict=True)]
            if check(n, rows, True):
                passed += 1
                require(side(2 * n, rows).normal is not None)
            else:
                failed += 1
        counts[n] = {"pass": passed, "fail": failed}
    require(counts[3]["pass"] == 224 and counts[2]["pass"] == 4)
    return counts


def late():
    rows = [0, 6, 18, 36, 66, 132, 156, 170]
    require(check(4, rows, True) == [0])
    real = side(8, rows)
    require(len(real.pivots) == 8 and real.odd_point is not None)
    # The all-positive row and seven indicators generate Gamma. Exhibit
    # four times an odd vector in it using exact integer coefficients.
    factors = (4, 2, -1, -3, -4, 0, -3, -1)
    gens = [255, *rows[1:]]
    require(
        [
            sum(a * (g >> j & 1) for a, g in zip(factors, gens, strict=True))
            for j in range(8)
        ]
        == [4, 0, 0, 0, 0, 0, 0, 0]
    )
    return {"signs": rows, "centers": [0], "real_rank": 8, "closed": False}


def random_tables(rng):
    passed = 0
    for n in range(4, 10):
        for j in range(60):
            rows = []
            c = rng.choice(even_words(n))
            for x in even_words(n):
                g = rng.randrange(1 << n)
                d = x ^ c
                if j % 2 and d and ((d & g).bit_count() + d.bit_count() // 2) % 2:
                    g ^= d & -d
                rows.append(lift(n, x, g))
            rng.shuffle(rows)
            result = check(n, rows, True)
            if j % 2:
                require(result and c in result)
            passed += int(bool(result))
    return {"total": 360, "pass": passed, "fail": 360 - passed}


def switched(rng):
    for n in range(3, 10):
        for _ in range(60):
            sites = rng.sample(range(n), 3)
            arms = tuple(2 * i + rng.randrange(2) for i in sites)
            pattern = rng.randrange(1 << n)
            data = {}
            for x in even_words(n):
                g = rng.randrange(1 << n)
                for a in arms:
                    i = a // 2
                    if ((g ^ pattern ^ (x if a % 2 else 0)) >> i) & 1:
                        g ^= 1 << i
                data[x] = lift(n, x, g)
            calls = []

            def ask(x, table=data, log=calls):
                log.append(table[x])
                return table[x]

            cert = branch_witness(n, ask, arms)
            verify_odd(n, calls, cert)
            rows = list(data.values())
            d = binary_rank([r ^ rows[0] for r in rows] + [(1 << (2 * n)) - 1])
            require(len(calls) == 4 * cert.tests <= 4 * (d - n + 1))
    return 420


def sharp(n):
    # Abstract table. Outside sites are positions 2,...,n-2.
    calls = []

    def ask(x):
        a = x >> 2 & ((1 << (n - 3)) - 1)
        g = 0
        if not x & 3 and not a & (a + 1):
            g = (1 << (a.bit_length() + 2)) if a.bit_length() < n - 3 else a << 2
        row = lift(n, x, g)
        calls.append(row)
        return row

    c = branch_witness(n, ask, (0, 2, 2 * n - 2))
    verify_odd(n, calls, c)
    require(len(calls) == len(set(calls)) == len(c.rows) == 4 * (n - 2))
    return {"sites": n, "face_tests": c.tests, "distinct_rows": len(c.rows)}


def seven():
    out = {}
    for name, w in (("cycle", CYCLE), ("A", FIRST), ("B", SECOND)):
        rows = [pack(x) for x in solve(w)]
        found = check(7, rows, True)
        require(found and len(found) == (64 if name == "cycle" else 1))
        if name != "cycle":
            require(
                found[0]
                == sum(
                    int((a - b) % 4 == 0) << i
                    for i, (a, b) in enumerate(zip(w[::2], w[1::2], strict=True))
                )
            )
        out[name] = found
    return out


if __name__ == "__main__":
    rng = Random(16001)
    print(
        json.dumps(
            {
                "exhaustive": tiny(),
                "later_failure": late(),
                "seven": seven(),
                "random": random_tables(rng),
                "branch_tables": switched(rng),
                "sharp_abstract": [sharp(n) for n in (3, 4, 7, 12, 70)],
            },
            indent=2,
        )
    )
