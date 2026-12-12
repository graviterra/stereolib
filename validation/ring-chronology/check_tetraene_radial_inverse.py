"""Recover four tetraene class fractions from three unlabelled carbon observables.

Read the exact coordinate recipe from check_tetraene_population_geometry.py --export.
Distance arithmetic uses integer coefficients of 1 and sqrt(2), with squared
distances in units of 10^-4 Å². No molecular reader or floating point is needed.
"""

import argparse
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path


DEFAULT = Path(__file__).resolve().parents[2] / "docs/papers/data/stereo-population/tetraene/coordinates.json"
HEIGHT_SQUARED = 16875  # h² = 27/16 Å²
DELTA = 4 * HEIGHT_SQUARED


def square(a, b):
    """Square a+b√2, returning the same two coefficients."""
    return a*a + 2*b*b, 2*a*b


def radial_law(projection, levels):
    counts = Counter()
    for i, j in combinations(range(16), 2):
        x, u, y, v = (a-b for a, b in zip(projection[i], projection[j], strict=True))
        xx, xu = square(x, u)
        yy, yv = square(y, v)
        counts[xx + yy + HEIGHT_SQUARED*(levels[i]-levels[j])**2, xu + yv] += 1
    return counts


def moments(counts):
    second = [0, 0]
    fourth = [0, 0]
    for (a, b), n in counts.items():
        c, d = square(a, b)
        second[0] += n*a
        second[1] += n*b
        fourth[0] += n*c
        fourth[1] += n*d
    return second, fourth


def run(path):
    recipe = json.loads(path.read_text())
    expected = {
        "molecule": "cyclohexadeca-1,5,9,13-tetraene",
        "double_bond_start_indices": [1, 5, 9, 13],
        "indexing": "zero-based ring order L0 A0 B0 R0 L1 A1 B1 R1 ...",
        "coordinate_units": "angstrom",
        "xy_encoding": "[a,b,c,d] means x=(a+b*sqrt(2))/100, y=(c+d*sqrt(2))/100",
        "z_encoding": "z=levels[i]*3*sqrt(3)/4",
    }
    for key, value in expected.items():
        if recipe.get(key) != value:
            raise ValueError(f"unexpected tetraene recipe field {key}")
    projection = recipe["projection"]
    assert len(projection) == 16
    poses = recipe["conformers"]
    assert sorted(row["bits"] for row in poses) == ["".join(s) for s in product("01", repeat=4)]
    classes = {}
    for row in poses:
        bits = tuple(map(int, row["bits"]))
        signs = [2*b-1 for b in bits]
        levels = [z for i in range(4) for z in (signs[i-1], 0, 0, signs[i])]
        assert levels == row["levels"]
        m = sum(x != y for x, y in combinations(signs, 2))
        a = sum(x != signs[i-1] for i, x in enumerate(signs))
        cls = {(0,0): "ZZZZ", (3,2): "two adjacent E", (4,2): "two opposite E",
               (4,4): "EEEE"}[m, a]
        counts = radial_law(projection, levels)
        assert cls == row["class"] and sum(counts.values()) == 120
        assert counts == classes.setdefault((m, a), counts)

    zero, adj, opp, all_e = (classes[key] for key in ((0,0), (3,2), (4,2), (4,4)))
    for shell in set().union(*classes.values()):
        assert zero[shell] + 2*opp[shell] + all_e[shell] == 4*adj[shell]

    # Each mismatched spacer pair moves four carbon pairs by DELTA in r².
    # Calibrate the two coefficients of S4 using the equally balanced poses.
    second0, fourth0 = moments(zero)
    _, fourth_o = moments(opp)
    _, fourth_e = moments(all_e)
    diff = [e-o for e, o in zip(fourth_e, fourth_o, strict=True)]  # twice coefficient of A
    assert any(diff)
    for (m, a), law in classes.items():
        second, fourth = moments(law)
        assert second == [second0[0] + 4*DELTA*m, second0[1]]
        for k in (0, 1):
            # S4 = S4(0) + (S4(opp)-S4(0)-diff)*M/4 + diff*A/2.
            assert 4*(fourth[k]-fourth0[k]) == (fourth_o[k]-fourth0[k]-diff[k])*m + 2*diff[k]*a

        # Each identity below holds pointwise, so it also holds in expectation
        # for every population, including arbitrary weights within each class.
        adjacent_numerator = 4*m - m*m
        assert adjacent_numerator == 3*int((m, a) == (3, 2))
        adjacent = adjacent_numerator // 3
        assert 4-m-adjacent == 4*int((m, a) == (0, 0))
        z = (4-m-adjacent)//4
        assert a - 2*(1-z) == 2*int((m, a) == (4, 4))
        e = a//2 - (1-z)
        assert 1-z-e-adjacent == int((m, a) == (4, 2))
    print("All 16 poses, 120 carbon pairs per pose: exact unlabelled squared-distance histograms.")
    print("Every shell satisfies 4 H(adjacent E) = H(all-Z) + 2 H(opposite E) + H(all-E).")
    print("Mean radial data have rank 3 with normalization. Adding the across-pose second moment of S2 gives rank 4.")
    print("Exact inverse verified at every pure pose; linearity recovers all four fractions for arbitrary mixtures.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coordinates", type=Path, default=DEFAULT)
    run(parser.parse_args().coordinates)
