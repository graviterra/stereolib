"""Two projected 84-carbon rings realizing the simplex and Hamming codes.

Verify both ideal and rounded sign tables, interval enclosures of all
arm perturbations and nonlocal clearances including explicit hydrogen
positions. With --out, also export and read every carbon model in RDKit.
"""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import FANO, edge_coefficients
from check_independent_polyene_arms import (
    ONE,
    SCALE,
    ZERO,
    add,
    bracket,
    extend,
    iv,
    left,
    lower,
    rotate,
    sector,
)
from check_metric_drawings import chemistry, ideal_lifts
from check_tether_existence import Interval
from contact_codes import solve
from metric_arm_witness import UNIT, drawing, enclose, particles, spatial
from polyene_projection import candidates, increments

ORDER = (1, 2, 4, 3, 6, 7, 5)
EDGES = [((j, (j + 1) % 7), ((j + 3) % 7, (j + 6) % 7)) for j in range(7)]
SCORES = (23, 27, 137, 96, 40, 19, 52)


def root(fn, lo, hi):
    """Preserve opposite certified signs and check continuity on the bracket."""
    fn(Interval(iv(lo).lo, iv(hi).hi))
    for _ in range(129):
        mid = (lo + hi) / 2
        s = fn(iv(mid))
        if s.hi < 0:
            lo = mid
        elif s.lo > 0:
            hi = mid
        else:
            break
    assert fn(iv(lo)).hi < 0 < fn(iv(hi)).lo
    return Interval(iv(lo).lo, iv(hi).hi)


def base():
    # cos(pi/7) is the unique root here. Its polynomial is increasing.
    u = root(
        lambda x: iv(8) * x * x * x - iv(4) * x + ONE - iv(4) * x * x, F(9, 10), F(1)
    )
    v = (ONE - u * u).sqrt()
    heading = (u, v, ZERO)
    steps = []
    for side in range(2):
        z = root(
            lambda t, i=side: extend(i, heading, t)[0],
            *bracket(side, F(v.lo + v.hi, 2 * SCALE)),
        )
        steps.append(extend(side, heading, z)[1])
    _, _, shift = sector(heading, steps)
    return heading, steps, shift


def make(coeffs):
    heading, steps, step = base()
    u, v, _ = heading
    c, s = u * u - v * v, (u + u) * v
    origin = (ZERO,) * 3
    co, si = ONE, ZERO
    rows = []
    blocks = []
    ratios = []
    for j, (a, b) in enumerate(coeffs):
        arms = []
        block = []
        for side, rise in enumerate([a, -b]):
            directions, ratio = enclose(steps[side], heading, rise)
            ratios.append(ratio)
            assert all(d[2].lo > 0 or d[2].hi < 0 for d in directions)
            points = particles(directions, heading)
            assert len(points) == 17
            arms.append(points[:6])
            for index, p in enumerate(points):
                # Six carbons, one vinyl H, ten methylene H in pairs.
                parent = index if index < 6 else (index - 5) // 2
                label = 12 * j + (5 - parent if side else 6 + parent)
                placed = add(origin, rotate(left(p) if side else p, co, si))
                block.append((label, int(index >= 6), placed))
        row = [left(w) for w in reversed(arms[1])] + arms[0]
        rows.append([add(origin, rotate(q, co, si)) for q in row])
        blocks.append(block)
        origin = add(origin, rotate(step, co, si))
        co, si = co * c - si * s, si * c + co * s
    assert all(x.lo <= 0 <= x.hi for x in origin)
    return rows, blocks, max(ratios)


def clearance(blocks, coeffs, signs):
    points = []
    z = 0
    for block, (a, b), (right, back) in zip(blocks, coeffs, signs, strict=True):
        z += b * back
        for label, h, (x, y, height) in block:
            depth = iv(F(z, UNIT)) + iv(back if label % 12 < 6 else right) * height
            points.append((label, h, (x, y, depth)))
        z += a * right
    assert z == 0 and len(points) == 238
    minima = [(100 * SCALE) ** 2] * 3
    for (j, h, p), (k, g, q) in combinations(points, 2):
        if min(abs(j - k), 84 - abs(j - k)) + h + g >= 4:
            minima[h + g] = min(minima[h + g], lower(p, q, False))
    return minima


def codes():
    first = {
        "".join("E" if (i & j).bit_count() % 2 else "Z" for j in ORDER)
        for i in range(8)
    }
    second = {format(i, "07b").translate(str.maketrans("01", "ZE")) for i in range(128)}
    second = {
        w
        for w in second
        if all(
            sum(x == y == "E" for x, y in zip(w, v, strict=True)) % 2 == 0
            for v in first
        )
    }
    assert len(first) == 8 and len(second) == 16
    return first, second


def verify(tag, coeffs, expected, out=None):
    rows, blocks, ratio = make(coeffs)
    view = drawing(rows)
    lifts = ideal_lifts(coeffs)
    assert set(lifts) == expected and candidates(view) == lifts
    assert len({tuple(x) for x in view["xy"]}) == 84
    counts = Counter(map(len, lifts.values()))
    if tag == "simplex":
        assert counts == {2: 8}
    else:
        assert counts == {2: 2, 4: 14}
        # Check that the small scalar scores introduced no extra orientations.
        for options in lifts.values():
            for pattern in options:
                balance = [0] * 7
                for pair, (r, lft) in zip(EDGES, pattern, strict=True):
                    i, j = pair[r != lft]
                    balance[i] += r
                    balance[j] -= r
                assert not any(balance)
    minima = list(
        map(
            min,
            zip(
                *(
                    clearance(blocks, coeffs, op)
                    for group in lifts.values()
                    for op in group
                ),
                strict=True,
            ),
        )
    )
    floors = [isqrt(v * 10**8) // SCALE for v in minima]
    assert all(a >= b for a, b in zip(floors, [34000, 24000, 20000], strict=True)), (
        floors
    )
    table = {"words": sorted(w.translate(str.maketrans("ZE", "01")) for w in expected)}
    solution = solve(table)
    assert solution["arity"] == 3 and solution["affine"]
    if out:
        for name, obj in (("projection", view), ("words", table), ("arity", solution)):
            (out / f"{tag}-{name}.json").write_text(json.dumps(obj, indent=2) + "\n")
        with (out / f"{tag}.sdf").open("w", encoding="ascii") as stream:
            for word, options in sorted(lifts.items()):
                for k, signs in enumerate(options):
                    chemistry(stream, f"{tag}-{k}", spatial(rows, coeffs, signs), word)
    return {
        "coefficients": coeffs,
        "signs_per_word": {w: len(opts) for w, opts in sorted(lifts.items())},
        "max_contraction_ratio_below_millionths": int(ratio * 10**6) + 1,
        "clearance_lower_1e-4_A_CC_CH_HH": floors,
        "axis_and_join_drift_units": increments(view)[1],
        "rank": solution["rank"],
        "minimum_arity": solution["arity"],
    }


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        help="export observations and read back V3000 coordinates using RDKit",
    )
    out = parser.parse_args().out
    if out:
        out.mkdir(parents=True, exist_ok=True)
    first, second = codes()
    report = {
        "column_order": ORDER,
        "scores": SCORES,
        "simplex": verify("simplex", [FANO[j - 1] for j in ORDER], first, out),
        "hamming": verify("hamming", edge_coefficients(EDGES, SCORES), second, out),
    }
    if out:
        import rdkit

        report["rdkit"] = rdkit.__version__
        (out / "fano.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
