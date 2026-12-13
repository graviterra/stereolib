"""Two sections of the same 8-alkene table, with exact and vacuous parity tests."""

import argparse
import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import pack
from check_shadow_closure import bits, from_signs, project, saturated_basis
from contact_codes import basis, span

# The first eight columns are four visible pairs. Each remaining sign
# is paired with its own independent sign. The masks list first signs
# and their companions as truth tables, bit x corresponding to input x.
MASKS = (166, 12, 96, 172, 58, 202, 80, 198, 30, 102, 252, 144)
ROWS = (
    (1, -1, 1, 0, -2, 1, 0, -2, 2, 0, 0, 0),
    (1, 0, -1, 0, -1, 1, 1, -2, 0, 1, 0, 0),
    (2, 1, 0, -2, -1, 1, 0, -2, 0, 0, 1, 0),
    (-2, 0, 1, 0, 1, -1, -2, 2, 0, 0, 0, 1),
)


def expand(row):
    return [*row[:8], *(a for value in row[8:] for a in (value, 0))]


def sign(mask, x):
    return 1 - 2 * ((mask >> x) & 1)


def pairs(row):
    return list(zip(row[::2], row[1::2], strict=True))


def read(row):
    return "".join("ZE"[s != t] for s, t in pairs(row))


def full():
    # Reconstruct and check the eight representatives and antipodes
    # independently of the unrestricted signs in the last four pairs.
    representatives = [[sign(mask, x) for mask in MASKS] for x in range(8)]
    expected = {tuple(t * a for a in row) for t in (-1, 1) for row in representatives}
    assert len(expected) == 16
    assert expected == {
        row
        for row in product((-1, 1), repeat=12)
        if all(dot(row, a) == 0 for a in ROWS)
    }
    assert all(mask.bit_count() % 2 == 0 for mask in MASKS)
    # Divide the sum of all eight exponent rows by two. This integer
    # point is in the span, and has odd reading on the first four sites.
    point = expand([mask.bit_count() // 2 for mask in MASKS])
    rows = [expand(row) for row in ROWS]
    assert all(dot(point, row) == 0 for row in rows)
    assert (project(bits(point), 8) & 15).bit_count() % 2 == 1
    return rows, point


def exact():
    # Route a sign around four locked joins. The unused pair choices
    # are tied to the first sign on the circuit.
    rows = []
    for a, b in [(2 * i + 1, (2 * i + 2) % 8) for i in range(4)] + [
        (2 * i, 0) for i in range(4, 8)
    ]:
        row = [0] * 16
        row[a] = 1
        row[b] = -1
        rows.append(row)
    return rows, None


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def fano():
    """Revisit the seven-site simplex example from code-seven.tex."""
    weights = [
        (168, 97),
        (59, -328),
        (-345, 262),
        (-320, -253),
        (192, 110),
        (118, 2),
        (1, 237),
    ]
    flat = [a for pair in weights for a in pair]
    models = [
        pairs(s) for s in product((-1, 1), repeat=14) if s[0] == 1 and dot(flat, s) == 0
    ]
    labels = (1, 2, 4, 3, 6, 7, 5)
    expected = {
        "".join("ZE"[(x & a).bit_count() % 2] for a in labels) for x in range(8)
    }
    assert len(models) == 8
    assert {read([arm for site in row for arm in site]) for row in models} == expected
    data = from_signs(models)
    assert data["word_rank"] == data["projected_saturation_rank"] == 3
    assert data["binary_rank"] == data["rational_rank"] == 8
    return data


def enumerate_models(rows, mode):
    coefficients = pack(rows, 16)
    flat = [x for pair in coefficients for x in pair]
    models = {}
    for row in product((-1, 1), repeat=16):
        accepted = dot(flat, row) == 0
        assert accepted == all(dot(row, a) == 0 for a in rows)
        if not accepted or row[0] < 0:
            continue
        word = read(row)
        assert word not in models
        models[word] = pairs(row)
    assert set(models) == {
        "".join(w) for w in product("ZE", repeat=8) if w[:4].count("E") % 2 == 0
    }
    lifts = [models[w] for w in sorted(models, reverse=True)]
    assert all(a == b for a, b in lifts[0])
    profile = from_signs(lifts)
    assert profile["word_rank"] == 7
    assert profile["projected_saturation_rank"] == (8 if mode == "full" else 7)
    reductions = saturated_basis(
        [[s for pair in model for s in pair] for model in lifts]
    )
    masks = span(basis(project(v, 8) for v in reductions))
    assert set(masks) == {
        m for m in range(256) if mode == "full" or (m & 15).bit_count() % 2 == 0
    }
    return coefficients, models, profile


def run(mode, out):
    if mode == "fano":
        if out is not None:
            raise ValueError("the Fano check uses sign equations only, omit --out")
        return fano()
    if mode not in ("exact", "full"):
        raise ValueError("unknown projection mode")
    from check_hamming_projection import ONE, ZERO, Projection, iv

    class Eight(Projection):
        def cosine(self):
            x = ZERO
            for _ in range(2):
                x = ((ONE + x) * iv("0.5")).sqrt()
            return x

    rows, point = full() if mode == "full" else exact()
    coefficients, models, profile = enumerate_models(rows, mode)
    data = Eight(8, 10**12, 10**32, Fraction(1, 10**37), 10**5).verify(
        coefficients, models, out
    )
    if out is not None:
        import rdkit

        data["rdkit"] = rdkit.__version__
        source = {
            "mode": mode,
            "equations": rows,
            "coefficients": coefficients,
            "integer_point": point,
            "lifts": models,
        }
        (out / "compiled.json").write_text(
            json.dumps(source, indent=2) + "\n", encoding="ascii"
        )
    return {
        **data,
        "mode": mode,
        "profile": profile,
        "coefficients": coefficients,
        "integer_point": point,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=["exact", "full", "fano"], required=True)
    parser.add_argument("--out", type=Path, help="write models and re-read with RDKit")
    args = parser.parse_args()
    if args.mode == "fano" and args.out is not None:
        parser.error("the Fano check uses sign equations only, omit --out")
    print(json.dumps(run(args.mode, args.out), indent=2))
