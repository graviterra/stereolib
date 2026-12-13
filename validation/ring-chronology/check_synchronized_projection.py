"""Project two synchronized 32-site closures of the same five-bit code."""

import argparse
import json
import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import pack
from check_dictionary_projection import projected
from check_shadow_closure import bits, from_signs, project, saturated_basis
from contact_codes import basis, span


def chi(x, j):
    return 1 - 2 * ((x >> j) & 1)


def first(v, i):
    return 2 * (3 * i + v)


def second(v, i):
    # The second arm at v is on the incoming edge of color i.
    return first((v - 1) % 3, i) + 1


def equations(mode):
    rows = []

    def add(*terms):
        row = [0] * 64
        for index, coefficient in terms:
            row[index] += coefficient
        rows.append(row)

    z = (48, 49, 51)
    add((49, 1), (50, -1))  # plain path, two copies of z_1
    for v in range(3):
        if mode == "large":
            add((z[v], -6), *((first(v, i), 1) for i in range(8)))
        for i in range(8):
            j = i % 3
            if mode == "clean":
                add((first(v, i), 1), (z[v], -1))
                if i != j:
                    add((second(v, i), 1), (second(v, j), -1))
            else:
                # Interpolate t_i = a_i chi_j(x) on the eight possible
                # exceptional positions x of the first-arm signs.
                same = [x for x in range(8) if x != i and chi(x, j) == chi(i, j)]
                add(
                    (second(v, i), chi(i, j)),
                    (z[v], -2),
                    *((first(v, x), 1) for x in same),
                )
    for j in range(3):
        for v in range(2):
            w = v + 1
            h = 2 * (26 + 2 * j + v)
            if mode == "clean":
                add(
                    (h, 2),
                    (z[v], -1),
                    (second(v, j), -1),
                    (z[w], -1),
                    (second(w, j), 1),
                )
            else:
                # For a color with bit j set, a+t=z+c_j. For an unset
                # color, a-t=z-c_j. This keeps the packed radix small.
                i = next(i for i in range(j, 8, 3) if chi(i, j) == -1)
                add(
                    (h, 2),
                    (first(v, i), -1),
                    (second(v, i), -1),
                    (first(w, j), -1),
                    (second(w, j), 1),
                )
            add((h, 1), (h + 1, 1), (z[v], -1), (z[w], -1))
    # In row order each equation solves one previously undetermined arm.
    # The large model first solves a_7 from the sum of all eight signs.
    known = set(z)
    for v in range(3):
        if mode == "clean":
            known.update(second(v, j) for j in range(3))
        else:
            known.update(first(v, i) for i in range(7))
    for row in rows:
        new = {i for i, a in enumerate(row) if a} - known
        assert len(new) == 1
        known.update(new)
    assert len(known) == 64
    return rows


def witnesses(mode, rows):
    # Fix z_0=1. In the clean section each vertex has three free second
    # signs. In the large section exactly one first sign differs from z.
    sparse = [[(i, a) for i, a in enumerate(row) if a] for row in rows]
    for tail in product((1, -1), repeat=2):
        z = (1, *tail)
        path = [(z[0], z[1]), (z[1], z[2])]
        for x in product(range(8), repeat=3):
            sync = []
            for j in range(3):
                for v in range(2):
                    w = v + 1
                    h = (z[v] * (1 + chi(x[v], j)) + z[w] * (1 - chi(x[w], j))) // 2
                    sync.append((h, z[v] + z[w] - h))
            pairs = []
            expected = []
            for i in range(8):
                a = [
                    (-p if mode == "large" and u == i else p)
                    for u, p in zip(x, z, strict=True)
                ]
                for v in range(3):
                    w = (v + 1) % 3
                    pairs.append((a[v], a[w] * chi(x[w], i % 3)))
                    expected.append(z[v] * z[w] * chi(x[0], i % 3))
            signs = pairs + path + sync
            # Check the unique real continuation before testing its signs.
            flat = [s for pair in signs for s in pair]
            assert all(sum(c * flat[i] for i, c in row) == 0 for row in sparse)
            valid = set(flat) <= {-1, 1}
            assert valid == (x[0] == x[1] == x[2])
            if not valid:
                continue
            expected.extend([a * b for a, b in path] * 4)
            assert [a * b for a, b in signs] == expected
            yield "".join("Z" if p == 1 else "E" for p in expected), signs


def check_quotient(mode, rows, models):
    """Construct eight generators of the extra classes and compare with exact saturation."""
    code = {bits(ch == "E" for ch in word) for word in models}
    lifts = [[s for pair in row for s in pair] for row in models.values()]
    base = lifts[0]
    differences = [
        [(a - b) // 2 for a, b in zip(row, base, strict=True)] for row in lifts
    ]
    differences.append(base)  # its antipode supplies this half-difference
    projected_basis = basis(project(x, 32) for x in saturated_basis(differences))
    image = set(span(projected_basis))
    if mode == "clean":
        assert image == code
        return {"cosets": 1, "parity_words": len(image)}

    # In length eight D is spanned by the affine functions of the three bits.
    # Hold the last vertex's pattern at zero. The first row is 11110000.
    patterns = [[int(i < 4) for i in range(8)], [1] * 8]
    patterns.extend([(i >> j) & 1 for i in range(8)] for j in range(2))
    extras = []
    for v, pattern in product(range(2), patterns):
        K = [[0] * 8 for _ in range(3)]
        K[v] = pattern
        z = [sum(a) // 2 for a in K]
        c = [
            [z[u] - sum(K[u][i] for i in range(8) if i >> j & 1) for j in range(3)]
            for u in range(3)
        ]
        values = [0] * 64
        for u, i in product(range(3), range(8)):
            j = i % 3
            values[first(u, i)] = z[u] - K[u][i]
            values[second(u, i)] = c[u][j] - chi(i, j) * K[u][i]
        for u in range(2):
            w = u + 1
            values[48 + 2 * u : 50 + 2 * u] = [z[u], z[w]]
            for j in range(3):
                h = (z[u] + c[u][j] + z[w] - c[w][j]) // 2
                start = 52 + 4 * j + 2 * u
                values[start : start + 2] = [h, z[u] + z[w] - h]
        assert all(
            sum(a * b for a, b in zip(row, values, strict=True)) == 0 for row in rows
        )
        extras.append(project(bits(values), 32))
    assert len(basis(extras)) == 8
    union = {w ^ x for w in code for x in span(extras)}
    assert union == image and len(union) == 8192
    example = "".join("ZE"[(extras[0] >> i) & 1] for i in range(32))
    assert extras[0] not in code and example == "EZE" * 4 + "Z" * 20
    return {
        "cosets": len(union) // len(code),
        "parity_words": len(union),
        "spurious_word": example,
    }


def run(mode, out):
    rows = equations(mode)
    coefficients = pack(rows, 64)
    models = dict(witnesses(mode, rows))
    assert len(models) == 32 and next(iter(models)) == "Z" * 32
    shadow = from_signs(list(models.values()))
    assert shadow["word_rank"] == 5
    assert shadow["rational_rank"] == 64 - len(rows)
    assert shadow["binary_rank"] == (12 if mode == "clean" else 16)
    assert shadow["projected_saturation_rank"] == (5 if mode == "clean" else 13)
    data = projected(coefficients, models, out)
    if out is not None:
        import rdkit

        data["rdkit"] = rdkit.__version__
        compiled = {"mode": mode, "coefficients": coefficients, "lifts": models}
        (out / "compiled.json").write_text(
            json.dumps(compiled, indent=2) + "\n", encoding="ascii"
        )
    return {
        **data,
        "mode": mode,
        "shadow": shadow,
        "quotient": check_quotient(mode, rows, models),
        "equations": len(rows),
        "maximum_absolute_coefficient": max(abs(x) for p in coefficients for x in p),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", required=True, choices=("clean", "large"))
    parser.add_argument("--out", type=Path, help="save and read back all RDKit models")
    args = parser.parse_args()
    print(json.dumps(run(args.mode, args.out), indent=2))
