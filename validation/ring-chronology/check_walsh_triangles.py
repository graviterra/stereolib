"""Check connected triangle padding, all old readings, and the finite phase count."""

import argparse
import json
import sys
from itertools import chain, product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import pack
from check_sparse_closure import rank
from contact_codes import bits, span, transpose

K = 8
OLD = [1 << i for i in range(K)] + [15, 170, 127]
MATCHINGS = (
    ((0, 1), (2, 3), (4, 5)),
    ((1, 2), (3, 4), (5, 6)),
    ((6, 7), (0, 2), (1, 3)),
)
J = ((K + 1) // 2).bit_length()


def checks():
    for o, mask in enumerate(OLD[K:], K):
        yield (o, *(i for i in range(K) if mask >> i & 1))


def build():
    n = len(OLD)
    assert len(MATCHINGS) == n - K
    edges = []
    for o, pairs in enumerate(MATCHINGS, K):
        assert len(pairs) == J and len(set(chain.from_iterable(pairs))) == 2 * J
        for a, b in pairs:
            assert 0 <= a < b < K
            edges.extend(((o, a), (a, b), (b, o)))
    labels = OLD + [OLD[a] ^ OLD[b] for a, b in edges]
    assert rank(labels) == K and len(set(labels)) == len(labels) and 0 not in labels
    # Every edge gives a three-column circuit joining its two ends and its new site.
    assert rank((1 << a) | (1 << b) for a, b in edges) == n - 1
    width = 2 * len(labels)
    rows = []
    for i in range(1, n):  # s_i = g = s_0
        row = [0] * width
        row[2 * i], row[0] = 1, -1
        rows.append(row)
    for i, (a, b) in enumerate(edges, n):  # 2(D_i - D_a + D_b)
        row = [0] * width
        for site, sign in ((i, 1), (a, -1), (b, 1)):
            row[2 * site : 2 * site + 2] = [sign, -sign]
        rows.append(row)
    for h, check in enumerate(checks()):
        row = [0] * width
        for i in check:
            row[2 * i : 2 * i + 2] = [1, -1]
        for j in range(J):
            row[0] -= 2 << j  # twice the reference sign, scaled by 2^j
            start = 2 * (n + 3 * (h * J + j))
            row[start : start + 6] = [-(1 << j)] * 6
        rows.append(row)
    return labels, edges, rows


def local_sums(triple):
    """Enumerate all six signs subject only to the three edge equations."""
    a, b, c = triple
    values = set()
    for signs in product((-1, 1), repeat=6):
        pairs = list(zip(signs[::2], signs[1::2]))
        if [(s - t) // 2 for s, t in pairs] == [a - b, b - c, c - a]:
            assert [s != t for s, t in pairs] == [a ^ b, b ^ c, c ^ a]
            values.add(sum(signs) // 2)
    return values


def exhaust():
    # Global sign reversal allows g=1. The old D's are then the old readings.
    sums = {p: local_sums(p) for p in product(range(2), repeat=3)}
    old = set(span(transpose(OLD, K)))
    for w in range(1 << len(OLD)):
        x = [(w >> i) & 1 for i in range(len(OLD))]
        admitted = True
        for check, matching in zip(checks(), MATCHINGS, strict=True):
            choices = [sums[x[check[0]], x[a], x[b]] for a, b in matching]
            rhs = {
                sum((1 + r) << j for j, r in enumerate(rs)) for rs in product(*choices)
            }
            weight = sum(x[i] for i in check)
            assert (weight in rhs) == (weight % 2 == 0)
            admitted &= weight in rhs
        assert admitted == (w in old)
    return len(old)


def lift(w, edges):
    pairs = [(1, 1 - 2 * (w >> i & 1)) for i in range(len(OLD))]
    for h, check in enumerate(checks()):
        half = sum(w >> i & 1 for i in check) // 2
        for j in range(J):
            target = 2 * (half >> j & 1) - 1
            free = iter((target, 1, -1))  # either one or three zero differences
            start = 3 * (h * J + j)
            for a, b in edges[start : start + 3]:
                d = (w >> a & 1) - (w >> b & 1)
                u = 0 if d else next(free)
                pairs.append((u + d, u - d))
    return pairs


def finite():
    n = 1 << 17
    k = n // 2
    j = ((k + 1) // 2).bit_length()
    sites = n + 3 * (n - k) * j
    m, d = 2 * sites, 49
    assert j == 16 and sites == 25 * n and 9 * m**2 < 1 << d
    assert k // j + 2 <= n - k and comb(k - 2 * j, 2) > (n - k) * j
    # Only the old linear readings and one quadratic phase per site are needed.
    cost = sites * (1 + d + comb(d, 2)) + n * (1 + d)
    assert cost == 30700 * n < 32768 * n == k * (n - k)
    assert sum(comb(n, i) for i in range(1, 5)).bit_length() < k
    return {
        "n": n,
        "k": k,
        "J": j,
        "N": sites,
        "m": m,
        "restriction": d,
        "description_bits": cost,
    }


def run(out=None):
    labels, edges, rows = build()
    n, size = len(OLD), len(labels)
    dual = span([sum(1 << i for i in check) for check in checks()])
    distance = min(h.bit_count() for h in dual if h)
    assert distance > 4
    coeffs = pack(rows, 2 * size)
    generators = transpose(labels, K)
    models = {}
    for w in span(generators):
        pairs = lift(w, edges)
        signs = list(chain.from_iterable(pairs))
        assert set(signs) <= {-1, 1}
        assert all(
            not sum(a * s for a, s in zip(row, signs, strict=True)) for row in rows
        )
        assert not sum(
            a * s + b * t for (a, b), (s, t) in zip(coeffs, pairs, strict=True)
        )
        word = "".join("ZE"[s != t] for s, t in pairs)
        assert word == bits(w, size).translate(str.maketrans("01", "ZE"))
        models[word] = pairs
    accepted = exhaust()
    assert len(models) == len({w[:n] for w in models}) == accepted == 1 << K
    if out is not None:
        out.mkdir(parents=True, exist_ok=True)
        table = {
            "offset": "0" * size,
            "generators": [bits(g, size) for g in generators],
        }
        compiled = {"labels": labels, "edges": edges, "coefficients": coeffs}
        for name, data in (
            ("generators", table),
            ("compiled", compiled),
            ("lifts", models),
        ):
            (out / f"{name}.json").write_text(json.dumps(data) + "\n", encoding="ascii")
    return {
        "k": K,
        "n": n,
        "J": J,
        "N": size,
        "original_dual_distance": distance,
        "old_readings": 1 << n,
        "lifts": accepted,
        "connected": True,
        "finite": finite(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="write generators, coefficients and lifts"
    )
    print(json.dumps(run(parser.parse_args().out), indent=2))
