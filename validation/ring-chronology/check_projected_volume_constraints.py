"""Replay fixed-projection sign decisions by exact determinants and a line arrangement."""

import json
import subprocess
import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

TOOLS = Path(__file__).resolve().parents[2] / "tools"
sys.path.insert(0, str(TOOLS))
from projected_volume_constraints import solve


def volume(points, heights, sites):
    """Use the actual lifted edge vectors, independently of the solver's row builder."""
    a, *others = sites
    u, v, w = [
        (
            points[i][0] - points[a][0],
            points[i][1] - points[a][1],
            heights[i] - heights[a],
        )
        for i in others
    ]
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def sign(x):
    return (x > 0) - (x < 0)


def replay_obstruction(points, sites, word, weights):
    assert len(weights) == len(word)
    assert all(weight >= 0 for weight, s in zip(weights, word) if s)
    assert sum(weight for weight, s in zip(weights, word) if s) == 1
    # Volumes at fixed projection are linear in heights. The unit-height lifts
    # span all lifts, so these exact identities check every coefficient.
    for i in range(len(points)):
        basis = [int(j == i) for j in range(len(points))]
        assert (
            sum(
                weight * (s or 1) * volume(points, basis, row)
                for weight, s, row in zip(weights, word, sites)
            )
            == 0
        )


def check(points, sites, word, feasible):
    assert len(sites) == len(word)
    answer = solve(points, [{"sites": row, "sign": s} for row, s in zip(sites, word)])
    assert answer["status"] == ("feasible" if feasible else "infeasible"), (
        word,
        answer,
    )
    if feasible:
        heights = answer["heights"]
        assert len(heights) == len(points) and all(type(h) is int for h in heights)
        assert tuple(sign(volume(points, heights, row)) for row in sites) == tuple(word)
    else:
        replay_obstruction(
            points, sites, word, list(map(Fraction, answer["multipliers"]))
        )


def five_site_arrangement():
    points = [(t, t * t) for t in range(5)]
    sites = list(combinations(range(5), 4))
    # Subtract the affine height plane of the first three sites. Every volume
    # is unchanged, and u and v at the last two sites range freely.
    rays = set()
    for row in sites:
        a = volume(points, (0, 0, 0, 1, 0), row)
        b = volume(points, (0, 0, 0, 0, 1), row)
        rays.update(((b, -a), (-b, a)))
    # The origin and boundary rays cover all lower-dimensional faces. The
    # sum of the bounding rays of each open sector lies in its interior.
    samples = {(0, 0), *rays}
    samples.update((a + c, b + d) for (a, b), (c, d) in combinations(rays, 2))
    possible = {
        tuple(sign(volume(points, (0, 0, 0, u, v), row)) for row in sites)
        for u, v in samples
    }
    assert len(possible) == 21
    assert sum(0 not in word for word in possible) == 10
    for word in product((-1, 0, 1), repeat=len(sites)):
        check(points, sites, word, word in possible)


def six_site_relation():
    points = [(t, t * t) for t in range(6)]
    sites = [
        tuple(int(c) - 1 for c in label)
        for label in ("1234", "1256", "1236", "1245", "1235", "1246")
    ]
    # [1234][1256] - [1235][1246] + [1236][1245] = 0. This word
    # would make all three terms positive, for every projection.
    word = (1, 1, 1, 1, 1, -1)
    check(points, sites, word, False)
    replay_obstruction(
        points, sites, word, [Fraction(v, 19) for v in (0, 3, 0, 10, 0, 6)]
    )
    # The three nonzero terms are deletion-minimal on this projection.
    circuit = [1, 3, 5]
    check(points, [sites[i] for i in circuit], [word[i] for i in circuit], False)
    for removed in circuit:
        retained = [i for i in circuit if i != removed]
        check(points, [sites[i] for i in retained], [word[i] for i in retained], True)
    for heights in ([t**3 for t in range(6)], [7, -3, 0, 0, 9, -5], [1] * 6):
        values = [volume(points, heights, row) for row in sites]
        a, b, c, d, e, f = values
        assert a * b - e * f + c * d == 0
        check(points, sites, list(map(sign, values)), True)
    check(points, sites, (1,) * 6, True)
    # Crossing the two axes or reversing an ordered tuple changes its sign.
    reflected = [(y, x) for x, y in points]
    check(reflected, sites, [-s for s in word], False)
    new_ids = [3, 0, 5, 2, 4, 1]
    relabelled = [points[new_ids.index(i)] for i in range(6)]
    new_rows = [tuple(new_ids[i] for i in (b, a, c, d)) for a, b, c, d in sites]
    check(relabelled, new_rows, [-s for s in word], False)
    check(relabelled, new_rows, (-1,) * 6, True)


def degeneracies_and_locks():
    row = (0, 1, 2, 3)
    flat = [(0, 0), (1, 2), (2, 4), (3, 6)]
    for s in (-1, 0, 1):
        check(flat, [row], [s], s == 0)
    # A repeated projected location can carry two independent heights.
    tiny = Fraction(1, 2**60)
    points = [(0, 0), (1, 0), (0, tiny), (0, 0)]
    check(points, [], [], True)
    for s in (-1, 1):
        check(points, [row], [s], True)
        check(points, [row, row], [0, s], False)
        check(points, [row, row], [s, -s], False)
    check(points, [row, row], [0, 0], True)
    # All 24 orderings measure the same lifted tetrahedron with permutation
    # parity. A joint witness must satisfy them on the same four heights.
    tuples = list(permutations(row))
    signs = [sign(volume(points, [0, 0, 0, 1], order)) for order in tuples]
    assert signs.count(1) == signs.count(-1) == 12
    check(points, tuples, signs, True)
    signs[-1] *= -1
    check(points, tuples, signs, False)
    try:
        solve(points, [{"sites": (0, 1, 2, 0), "sign": 0}])
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted a repeated physical site in a four-site request")



def check_array_fields(script, problem):
    for field in problem:
        for bad in ({}, ""):
            result = subprocess.run([sys.executable, TOOLS / script],
                                    input=json.dumps({**problem, field: bad}),
                                    capture_output=True, text=True)
            assert result.returncode == 2 and not result.stdout
            assert f"{field} must be an array" in result.stderr


def command_line():
    script = "projected_volume_constraints.py"
    check_array_fields(script, {"points": [[0, 0]], "constraints": []})
    # A tiny exact projected area makes the unit-margin witness 4501 digits.
    request = {"points": [[0, 0], [1, 0], [0, "1e-4500"], [0, 0]],
               "constraints": [{"sites": [0, 1, 2, 3], "sign": "+"}]}
    result = subprocess.run([sys.executable, TOOLS / script], input=json.dumps(request),
                            check=True, text=True, capture_output=True)
    answer = json.loads(result.stdout, parse_int=str)
    unit_margin = "1" + "0" * 4500
    assert answer["status"] == "feasible"
    assert answer["heights"] in (["-" + unit_margin, "0", "0", "0"],
                                 ["0", "0", "0", unit_margin])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    five_site_arrangement()
    six_site_relation()
    degeneracies_and_locks()
    command_line()
    print(
        "Verified all 243 five-site words (21 feasible), the six-site relation, "
        "deletion-minimal obstruction, relabellings, coplanarity and degenerate projections."
    )
