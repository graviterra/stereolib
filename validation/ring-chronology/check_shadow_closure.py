"""Compare binary readings to the reductions of the full integer lattice."""

import json
import sys
from itertools import product
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_table_projection import example as clustered
from check_walsh_projection import example as paired
from contact_codes import basis, span
from table_ring_closure import compile_table
from walsh_ring_closure import compile_table as walsh_table
from walsh_ring_closure import witness


def bits(row):
    return sum((x % 2) << j for j, x in enumerate(row))


def saturated_basis(rows):
    """Primitive rows with earlier pivot entries zero and odd new pivot.

    Their reductions are independent. Since the rows span over Q, no
    additional independent reductions can occur in the saturated lattice.
    """
    pivots = {}
    for source in rows:
        row = list(source)
        for j, prev in pivots.items():
            if row[j]:
                row = [prev[j] * a - row[j] * b for a, b in zip(row, prev, strict=True)]
                scale = gcd(*row)
                if scale > 1:
                    row = [a // scale for a in row]
        if any(row):
            scale = gcd(*row)
            row = [a // scale for a in row]
            j = next(i for i, x in enumerate(row) if x % 2)
            pivots[j] = row
    mod = basis(map(bits, pivots.values()))
    assert len(mod) == len(pivots)
    return mod


def project(mask, n):
    return sum((((mask >> (2 * i)) ^ (mask >> (2 * i + 1))) & 1) << i for i in range(n))


def profile(rows):
    # The base exponent is zero. The rows include the global complement
    # of zero, so complementing any other row adds no dimensions.
    n = len(rows[0]) // 2
    assert (0,) * (2 * n) in rows and (1,) * (2 * n) in rows
    actual = {project(bits(row), n) for row in rows}
    mod = basis(map(bits, rows))
    sat = saturated_basis(rows)
    shadow = basis(project(x, n) for x in sat)
    assert basis([*mod, *sat]) == sat
    assert basis([*actual, *shadow]) == shadow
    return (
        {
            "sites": n,
            "words": len(actual),
            "binary_rank": len(mod),
            "rational_rank": len(sat),
            "word_rank": len(basis(actual)),
            "projected_saturation_rank": len(shadow),
        },
        actual,
        shadow,
    )


def seven():
    w = (1, -1, -1, 2, 2, 2, -5)
    r, t = (0, 1, 2, 6), (3, 4, 5)

    def admissible(row):
        d = [a - b for a, b in zip(row[::2], row[1::2], strict=True)]
        return sum(
            k * (row[2 * i] + row[2 * i + 1]) for i, k in enumerate(w)
        ) == 0 and all(len({d[i] for i in group}) == 1 for group in (r, t))

    rows = [row for row in product((0, 1), repeat=14) if admissible(row)]
    data, actual, shadow = profile(rows)
    added = sum(1 << i for i in t)
    sample = tuple(
        x for i in range(7) for x in (int(i in t) - 3 * (i == 0), -3 * (i == 0))
    )
    assert admissible(sample) and project(bits(sample), 7) == added
    assert data["rational_rank"] == 8 and actual == {0, 127}
    assert set(span(shadow)) == {0, added, 127 ^ added, 127}
    return {**data, "signings": len(rows), "added_mask": format(added, "07b")[::-1]}


def from_signs(signings):
    base = [s for pair in signings[0] for s in pair]
    rows = [
        tuple(
            int(s != b)
            for s, b in zip((s for pair in model for s in pair), base, strict=True)
        )
        for model in signings
    ]
    rows.append((1,) * len(base))
    data, _, _ = profile(rows)
    assert data["words"] == len(signings)
    return data


def run():
    _, table = paired()
    walsh = walsh_table(table)
    direct = compile_table(clustered())
    result = {
        "seven": seven(),
        "repetition_branch": from_signs(
            list(compile_table({"words": ["0" * 7, "1" * 7]})["lifts"].values())
        ),
        "cluster": from_signs(list(direct["lifts"].values())),
        "paired_representatives": from_signs([witness(walsh, u) for u in range(512)]),
    }
    assert result["repetition_branch"]["projected_saturation_rank"] == 1
    for name, expected in (
        ("cluster", (26, 26, 7, 7)),
        ("paired_representatives", (12, 12, 9, 9)),
    ):
        assert (
            tuple(
                result[name][key]
                for key in (
                    "binary_rank",
                    "rational_rank",
                    "word_rank",
                    "projected_saturation_rank",
                )
            )
            == expected
        )
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(run(), indent=2))
