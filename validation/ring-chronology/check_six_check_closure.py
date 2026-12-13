"""Independent finite cut tests for arbitrary six-check integer closures.

Certify the capacities for every reduced case and all 63 nontrivial
cuts up to complements. Then exercise the construction under arbitrary
syndromes, repeated labels, zero columns and both basis exchanges.
"""

import json
import sys
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from six_check_closure import alternatives, build, change_basis, lift

EVEN = {m for m in range(128) if m.bit_count() % 2 == 0}
SIX = [127 ^ (1 << i) for i in range(7)]
CUTS = [m for m in range(1, 128) if m.bit_count() <= 3]
Q = 15
A = 71
B = 77


def sums(rows):
    out = [0]
    for row in rows:
        out += [x ^ row for x in out]
    return out


def support(v):
    assert all(0 <= j < 7 and t in (-1, 1) for j, t in v)
    assert len({j for j, _ in v}) == len(v)
    assert sum(t for _, t in v) == 0
    return sum(1 << j for j, _ in v)


def check_options(rank):
    for mask in EVEN:
        a, b = alternatives(mask, rank)
        assert support(a) ^ support(b) == mask
        sizes = {0: (0, 0), 2: (2, 2), 4: (2, 2), 6: (4, 2)}
        assert (len(a), len(b)) == sizes[mask.bit_count()]
        if mask.bit_count() == 2:
            u, v = [i for i in range(7) if mask >> i & 1]
            assert support(a) & support(b) == 1 << ((u + v) * 4 % 7)
        for option in (a, b):
            if len(option) == 2:
                assert tuple(t for _, t in option) == (1, -1)


def cut_certificate(rank, required):
    """Use one guaranteed copy of each indicated low column.

    Count a crossing only if both alternatives cross the cut. Repeated
    high terms cancel in pairs. Try every sign, or absence, on each
    distinct remaining four-entry vector. The crossing count and the
    demand have the same parity for an admissible word.
    """
    low = [alternatives(v, rank) for v in required if v.bit_count() in (2, 4)]
    high = {alternatives(v, rank)[0] for v in SIX[rank:]}
    minima = [100] * 3
    maxima = [0] * 3
    critical = []
    for cut in CUTS:
        k = cut.bit_count() - 1
        forced = sum(
            all((support(v) & cut).bit_count() == 1 for v in pair) for pair in low
        )
        minima[k] = min(minima[k], forced)
        terms = [sum(t for j, t in vector if cut >> j & 1) for vector in high]
        for signs in product((-1, 0, 1), repeat=len(terms)):
            demand = abs(sum(t * s for t, s in zip(terms, signs, strict=True)))
            maxima[k] = max(maxima[k], demand)
            if demand >= 2:
                critical.append(forced)
            assert forced + (demand - forced) % 2 >= demand
    if rank >= 4:
        return {"min_forced_at_demand_two": min(critical), "max_demand": max(maxima)}
    return {"min_forced_crossings": minima, "max_demand": maxima}


def finite_proof():
    assert len(CUTS) == 63 and set(sums(SIX[:6])) == EVEN
    assert reduce(xor, SIX) == 0
    report = {}
    for rank in range(7):
        check_options(rank)
        missing_span = set(sums(SIX[:rank]))
        if rank <= 3:
            # All columns outside the span of missing labels must occur.
            report[str(rank)] = cut_certificate(rank, EVEN - missing_span)
            continue
        for v in SIX[rank:]:
            assert support(alternatives(v, rank)[0]) == Q
        report[f"{rank}-Q"] = cut_certificate(rank, {Q})
        report[f"{rank}-AB"] = cut_certificate(rank, {A, B})
        if rank < 6:
            assert not {A, B} & missing_span
    # Rank six with Q and one of A,B missing. The other five basis
    # vectors together with Q form a basis whose sum is also missing.
    for j, target in ((3, A), (1, B)):
        basis = SIX[:6]
        basis[j] = Q
        assert set(sums(basis)) == EVEN and reduce(xor, basis) == target
    return report


def examples():
    for rank in range(7):
        units = {1 << j for j in range(rank)}
        yield rank, units
        if rank in (2, 3):
            yield rank, set(range(1, 1 << rank))
        if rank >= 4:
            yield rank, units | {15}
    for extra in (56, 50):
        yield 6, {1, 2, 4, 8, 16, 32, 15, extra}


def check_instance(rank, missing):
    labels = sorted(set(range(1, 64)) - missing)
    # Include two extra copies of each label and two zero columns.
    columns = labels + [0] + labels[::-1] + [0] + labels
    actual, images = change_basis(columns)
    assert actual == rank and set(images.values()) == EVEN
    assert all(
        images[x] == y for x, y in enumerate(sums([images[1 << k] for k in range(6)]))
    )
    unavailable = {images[x] for x in missing}
    assert set(SIX[:rank]) <= unavailable
    if rank >= 4 and Q in unavailable and unavailable & {A, B}:
        assert set(SIX) <= unavailable
    if rank == 6 and missing & {56, 50}:
        assert set(SIX) <= unavailable

    # Solve the binary equations independently to choose a test word.
    solutions = {0: ()}
    for i, x in enumerate(labels):
        if x not in solutions:
            solutions.update({y ^ x: t + (i,) for y, t in solutions.items()})
    assert len(solutions) == 64
    for syndrome in range(64):
        pairs, coeffs = build(columns, syndrome)
        baseline = 0
        base = len(columns) + 1
        for x, (z, e), (a, b) in zip(columns, pairs, coeffs, strict=True):
            baseline ^= support(z)
            assert support(z) ^ support(e) == images[x]
            assert (z, e) in (
                alternatives(images[x], rank),
                alternatives(images[x], rank)[::-1],
            )
            for v, total in ((z, a + b), (e, a - b)):
                assert total == 2 * sum(t * base**j for j, t in v if j < 6)
        assert baseline == images[syndrome]
        bits = [(i + syndrome).bit_count() % 2 for i in range(len(columns))]
        residual = syndrome
        for bit, x in zip(bits, columns, strict=True):
            residual ^= bit * x
        for i in solutions[residual]:
            bits[i] ^= 1
        word = "".join("ZE"[bit] for bit in bits)
        signs = lift(columns, word, syndrome)
        assert all(
            r in (-1, 1) and lft == r * (-1) ** bit
            for bit, (r, lft) in zip(bits, signs, strict=True)
        )
        assert (
            sum(a * r + b * lft for (r, lft), (a, b) in zip(signs, coeffs, strict=True))
            == 0
        )
        balances = [0] * 7
        for (r, _), pair, bit in zip(signs, pairs, bits, strict=True):
            for j, t in pair[bit]:
                balances[j] += t * r
        assert not any(balances)


def small():
    """Enumerate all arm assignments directly on a small repeated input."""
    columns = [5, 8, 16, 32, 1, 2, 0, 5]
    for syndrome in (0, 17, 63):
        _, coeffs = build(columns, syndrome)
        target = set()
        found = set()
        for bits in product((0, 1), repeat=len(columns)):
            if (
                reduce(xor, (x for x, b in zip(columns, bits, strict=True) if b), 0)
                == syndrome
            ):
                target.add(bits)
            values = [
                a - b if bit else a + b
                for bit, (a, b) in zip(bits, coeffs, strict=True)
            ]
            if any(
                sum(x * s for x, s in zip(values, signs, strict=True)) == 0
                for signs in product((-1, 1), repeat=len(columns))
            ):
                found.add(bits)
        assert found == target and len(target) == 4


def verify():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    report = finite_proof()
    cases = list(examples())
    for rank, missing in cases:
        check_instance(rank, missing)
    small()
    return {
        "cuts_per_case": len(CUTS),
        "capacities": report,
        "construction_replays": len(cases) * 64,
        "eight_site_sign_tables": 3,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
