"""Exhaustive one-check instance of the signed chord equation (G6)."""

import argparse
import json
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import pack
from contact_codes import bits, transpose

N = 10
CHECK = 0b0101010101
CHORDS = [(a, b) for a, b in combinations(range(N + 1), 2) if b > a + 1]


def path(a, b):
    return (1 << b) - (1 << a)


def equations(check, correction):
    width = 2 * (N + len(CHORDS))
    for j, (a, b) in enumerate(CHORDS, N):
        row = [0] * width
        row[2 * j : 2 * j + 2] = [1, -1]
        row[2 * a : 2 * b] = [-1, 1] * (b - a)
        yield row
    # Twice the residual in G6. Every chord has coefficient one.
    row = []
    for j in range(N):
        v = (check ^ correction) >> j & 1
        row.extend([v, -v])
    row[0] += 2 * (len(CHORDS) % 2)
    yield row + [1, 1] * len(CHORDS)


def example():
    # Site zero is determined by the other nine sites of the path.
    labels = [CHECK >> 1] + [1 << i for i in range(N - 1)]
    prefix = [0]
    for x in labels:
        prefix.append(prefix[-1] ^ x)
    labels.extend(prefix[a] ^ prefix[b] for a, b in CHORDS)
    assert len(set(labels)) == len(labels) and 0 not in labels
    return labels


def run(out):
    correction = 0
    for a, b in CHORDS:
        correction ^= path(a, b)
    assert correction == (1 << N) - 1
    labels = example()
    rows = list(equations(CHECK, correction))
    coeffs = pack(rows, 2 * len(labels))
    models = {}
    accepted = 0
    least = len(CHORDS)
    for w in range(1 << N):
        p = [(w & ((1 << i) - 1)).bit_count() % 2 for i in range(N + 1)]
        d = [p[i + 1] - p[i] for i in range(N)]
        chord_d = [p[b] - p[a] for a, b in CHORDS]
        available = chord_d.count(0)
        least = min(least, available)
        assert available >= N + 1
        # All signed sums on the inactive chords have this exact range.
        attainable = range(-available, available + 1, 2)
        sums = [0]
        for e in d:
            sums += [z + e for z in sums]
        for check in range(1 << N):
            target = -sums[check ^ correction] - len(CHORDS) % 2
            ok = target in attainable
            assert ok == ((check & w).bit_count() % 2 == 0)
            accepted += ok
            if not ok or check != CHECK:
                continue
            plus = (available + target) // 2
            supply = iter([1] * plus + [-1] * (available - plus))
            signs = []
            for j, delta in enumerate(d + chord_d):
                u = 0 if delta else (1 if j < N else next(supply))
                signs.extend([u + delta, u - delta])
            assert signs[0] == 1 and all(abs(x) == 1 for x in signs)
            assert all(
                not sum(x * y for x, y in zip(row, signs, strict=True)) for row in rows
            )
            pairs = list(zip(signs[::2], signs[1::2], strict=True))
            assert not sum(
                a * s + b * t for (a, b), (s, t) in zip(coeffs, pairs, strict=True)
            )
            word = "".join("ZE"[s != t] for s, t in pairs)
            assert word == "".join("ZE"[((w >> 1) & x).bit_count() % 2] for x in labels)
            models[word] = pairs
    assert len(models) == 512 and least == 16 and accepted == 524800
    if out is not None:
        out.mkdir(parents=True, exist_ok=True)
        data = {
            "offset": "0" * len(labels),
            "generators": [bits(r, len(labels)) for r in transpose(labels, N - 1)],
        }
        for name, value in (
            ("generators", data),
            ("compiled", {"coefficients": coeffs, "labels": labels}),
            ("lifts", models),
        ):
            (out / f"{name}.json").write_text(
                json.dumps(value) + "\n", encoding="ascii"
            )
    return {
        "sites": len(labels),
        "chords": len(CHORDS),
        "minimum_available": least,
        "cuts": 1 << N,
        "checks": 1 << N,
        "accepted_cut_check_pairs": accepted,
        "example_lifts": len(models),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="write the example table, coefficients and signs"
    )
    print(json.dumps(run(parser.parse_args().out), indent=2))
