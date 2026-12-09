"""Exact examples for a straight-bond special conformal path."""

import gzip
import sys
from pathlib import Path

import sympy as s

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from conformal_bond_motion import first_obstruction, orientation_polynomial


def image(x, a):
    x, a = map(s.Matrix, (x, a))
    q = x.dot(x)
    return (x - a * q) / (1 - 2 * a.dot(x) + a.dot(a) * q)


def diether():
    """The archived origin as pole, on the three reversal-pair starting records."""
    data = (
        Path(__file__).resolve().parents[2]
        / "docs/papers/data/diether-hydrogenation/mmff-stereo-orbits.sdf.gz"
    )
    records = gzip.decompress(data.read_bytes()).decode().split("$$$$")
    expected = {"RRRS": (43, -1096), "RSRS": (43, -1068), "SRSS": (19, -887)}
    found = set()
    for rec in records:
        if ">  <ParentState>\nnegative\n" not in rec:
            continue
        code = rec.split(">  <OrderedCIP>\n", 1)[1].splitlines()[0]
        if code not in expected:
            continue
        h, rounded = expected[code]
        atoms = {}
        symbols = {}
        for line in (
            rec.split("M  V30 BEGIN ATOM\n")[1].split("M  V30 END ATOM")[0].splitlines()
        ):
            cols = line.split()
            atoms[int(cols[2])] = s.Matrix([s.Rational(v) for v in cols[4:7]])
            symbols[int(cols[2])] = cols[3]
        neigh = []
        for line in (
            rec.split("M  V30 BEGIN BOND\n")[1].split("M  V30 END BOND")[0].splitlines()
        ):
            i, j = map(int, line.split()[4:6])
            if h in (i, j):
                k = j if h == i else i
                if symbols[k] != "H":
                    neigh.append(k)
        assert symbols[h] == "C" and len(neigh) == 3
        xyz = [atoms[k] for k in [h, *neigh]]
        m = s.Matrix([list(v) + [1] for v in xyz])
        mq = m.copy()
        mq[:, 3] = s.Matrix([v.dot(v) for v in xyz])
        power = -mq.det() / m.det()
        assert power < 0 and round(power * 100) == rounded
        # One selected ray approaching the archive origin, from +z infinity.
        # Translate by +z before K_{t z}, whose terminal pole is +z.
        direction = s.Matrix([0, 0, 1])
        poly = orientation_polynomial([v + direction for v in xyz], direction)
        assert s.simplify(poly.eval(1) / poly.eval(0) - power) == 0
        assert poly.eval(0) * poly.eval(1) < 0
        found.add(code)
        print(
            f"Negative {code}: C{h}, origin power {float(power):.4f} square angstroms."
        )
    assert found == set(expected)


def main():
    d = (0, 0, 1)
    edges = [(0, 1), (2, 3)]
    half = s.Rational(1, 2)

    # Prescribe the exact coplanar picture halfway along the actual path.
    def inverse(rows, dir=d):
        return [image(x, [-half * k for k in dir]) for x in rows]

    target = [(0, -1, 1), (0, 2, 1), (-1, 0, 1), (3, 0, 1)]
    src = inverse(target)
    poly = orientation_polynomial(src, d)
    assert (
        poly.degree() == 2
        and poly.eval(half) == 0
        and poly.eval(0) != 0
        and poly.eval(1) != 0
    )
    assert first_obstruction(src, edges, d) == ("bond-intersection", (0, 1, 2, 3), half)
    assert first_obstruction(src, [], d, [(0, 1, 2, 3)]) == (
        "tetrahedron",
        (0, 1, 2, 3),
        half,
    )
    for t in (s.Rational(1, 3), s.Rational(3, 4)):
        a = t * s.Matrix(d)
        D = s.prod(1 - 2 * a.dot(x) + a.dot(a) * x.dot(x) for x in src)
        rows = [list(image(x, a)) + [1] for x in src]
        assert poly.eval(t) == s.Matrix(rows).det() * D

    near = inverse([*target[:2], (2, 0, 1), (3, 0, 1)])
    assert orientation_polynomial(near, d).eval(half) == 0
    assert first_obstruction(near, edges, d) is None
    # The four vertices stay coplanar throughout, but a contact occurs inside.
    dx = (1, 0, 0)
    flat = inverse([(-1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 0, 0)], dx)
    assert orientation_polynomial(flat, dx).is_zero
    event = first_obstruction(flat, edges, dx)
    assert event and event[0] == "bond-intersection" and event[2] == half
    tangent = [(3, 1, 0), (1, 1, 0), (2, 2, 0), (2, 1, 1)]
    tang = orientation_polynomial(tangent, dx)
    assert (
        tang.eval(half) == tang.diff().eval(half) == 0
        and tang.eval(0) * tang.eval(1) > 0
    )
    assert first_obstruction(tangent, [], dx, [(0, 1, 2, 3)])[2] == half
    square = [(-1, -1, 0), (1, -1, 0), (1, 1, 0), (-1, 1, 0)]
    assert first_obstruction(square, edges, d) is None
    assert first_obstruction(square, [], d, [(0, 1, 2, 3)]) == (
        "tetrahedron",
        (0, 1, 2, 3),
        0,
    )
    assert (
        first_obstruction([(0, 1, 0), (0, 2, 0), (0, 3, 0)], [(0, 2)], (0, 0, 0))[0]
        == "vertex-on-bond"
    )
    assert (
        first_obstruction(
            [(0, 1, 0), (0, 2, 0), (0, 3, 0)], [(0, 1), (0, 2)], (0, 0, 0)
        )[0]
        == "incident-overlap"
    )
    assert first_obstruction([(0, 0, 2)], [], d) == ("pole", (0,), half)
    diether()
    print(
        "Conformal pole, interior crossing, near miss, tetrahedra, persistent coplanarity, incident edges and isolated atom checked."
    )


if __name__ == "__main__":
    main()
