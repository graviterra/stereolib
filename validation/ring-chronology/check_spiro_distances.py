"""Check a spiro family by exact endpoint spectra, residue certificates and CIP.

All lengths and incident angles refer to labelled heavy atoms. The coordinates
are synthetic. Reflected products are metric solutions, with no steric screen.
"""

import argparse
import json
import sys
from itertools import combinations, pairwise, product
from math import isqrt, sqrt
from pathlib import Path

import numpy as np
from rdkit import Chem
from rdkit.Chem import AllChem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_all_view_molecules import cip
from check_hand_reorientations import square
from hand_reorientations import Reflections, plane
from stereo_all_views import cross, dot, sub

SCALE = 10000


def chain(m):
    mol = Chem.RWMol()

    def atom(k):
        return mol.AddAtom(Chem.Atom(k))

    def bond(a, b):
        mol.AddBond(a, b, Chem.BondType.SINGLE)

    for _ in range(m + 2):
        atom("C")
    rings = []
    stars = []
    for i in range(m + 1):
        x, y, z = atom("N" if i % 2 == 0 else "O"), atom("C"), atom("S")
        for path in ((i, x, i + 1), (i, y, z, i + 1)):
            for a, b in pairwise(path):
                bond(a, b)
        rings.append([i, x, i + 1, y, z])
        if i:
            stars.append([i, rings[i - 1][1], rings[i - 1][4], x, y])
            mol.GetAtomWithIdx(i).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
    mol = mol.GetMol()
    Chem.SanitizeMol(mol)
    bags = [rings[0]]
    for i in range(m):
        bags.extend((stars[i], rings[i + 1]))
    return mol, bags


def embed(mol):
    h = Chem.AddHs(mol)
    params = AllChem.ETKDGv3()
    params.randomSeed = 9301
    params.numThreads = 1
    params.maxIterations = 150
    params.useRandomCoords = True
    assert AllChem.EmbedMolecule(h, params) == 0
    assert AllChem.MMFFOptimizeMolecule(h, maxIters=2000) == 0
    return [
        [round(k * SCALE) for k in row]
        for row in Chem.RemoveHs(h).GetConformer().GetPositions()
    ]


def planes(data, bags):
    system = Reflections(data)
    pairs = {p for bag in bags for p in combinations(sorted(bag), 2)}
    assert pairs == square(system.fw)
    seen = set()
    axes = []
    for j, bag in enumerate(bags):
        pts = [data["xyz"][i] for i in bag]
        assert any(
            dot(sub(a, b), cross(sub(c, b), sub(d, b)))
            for a, b, c, d in combinations(pts, 4)
        )
        if seen:
            cut = seen.intersection(bag)
            assert len(cut) == 3 and cut.issubset(bags[j - 1])
            a, b, c = (data["xyz"][i] for i in cut)
            assert any(cross(sub(a, b), sub(c, b)))
            axes.append(plane(data["xyz"], sum(1 << i for i in cut)))
        seen.update(bag)
    m = len(axes) // 2
    assert len(system.blocks) == m
    assert len(Reflections(dict(data, known=[[0, m + 1]])).blocks) == 1
    return axes, pairs


def endpoints(start, axes):
    """Return scaled points. The first plane applied is the low word bit."""
    den = 1
    pts = [tuple(start)]
    for a, h in axes:
        q = dot(a, a)
        turned = []
        for p in pts:
            s = 2 * (dot(p, a) - den * h)
            turned.append(tuple(q * x - s * y for x, y in zip(p, a, strict=True)))
        pts = [tuple(q * x for x in p) for p in pts] + turned
        den *= q
    return pts, den


def prefix(e):
    value = 0
    for bit in e:
        value ^= int(bit)
        yield value


def spectrum(m, xyz, axes, valid):
    pts, den = endpoints(xyz[m + 1], reversed(axes))
    start = [den * x for x in xyz[0]]
    rows = sorted(
        (dot(delta, delta), i) for i, p in enumerate(pts) if (delta := sub(p, start))
    )
    assert len(rows) == 1 << (2 * m)
    assert len({s for s, _ in rows}) == len(rows)
    unit = (den * SCALE) ** 2

    def reading(row):
        s, i = row
        word = f"{i:0{2 * m}b}"
        flips = "".join(map(str, list(prefix(word))[::2]))
        return {
            "steps": word,
            "flips": flips,
            "angstrom": sqrt(s / unit),
            "squared_numerator": str(s),
        }

    # Rationalize each difference before converting to double.
    def near(a, b):
        return ((b[0] - a[0]) / unit) / (sqrt(b[0] / unit) + sqrt(a[0] / unit))

    def closest(seq):
        if len(seq) < 2:
            return None
        # Each consecutive difference of floor roots is within one
        # numerator tick of the exact gap. Certify a strict minimum.
        roots = [isqrt(value) for value, _ in seq]
        gaps = [b - a for a, b in pairwise(roots)]
        minimum = min(gaps)
        j = gaps.index(minimum)
        assert all(d > minimum + 2 for k, d in enumerate(gaps) if k != j)
        a, b = seq[j : j + 2]
        return {"gap": near(a, b), "pair": [reading(a), reading(b)]}

    indices = set(valid)
    return {
        "count": len(rows),
        "low": sqrt(rows[0][0] / unit),
        "high": sqrt(rows[-1][0] / unit),
        "all": closest(rows),
        "clearance_2.9": closest([row for row in rows if row[1] in indices]),
        "squared_denominator": str(unit),
    }


def residues(pts, den, p):
    inv = pow(den, -1, p)
    return np.asarray([[v * inv % p for v in row] for row in pts], dtype=np.uint64)


def certificate(m, xyz, axes):
    """Prove distinctness. An equal rational pair would match both residues."""
    left = endpoints(xyz[0], axes[:m])
    right = endpoints(xyz[m + 1], reversed(axes[m:]))
    n = 1 << m
    primes = (1000000007, 1000000009)
    table = np.zeros((n, n), dtype=np.uint64)
    for p in primes:
        x, y = residues(*left, p), residues(*right, p)
        xx = np.sum(x * x, axis=1)
        yy = np.sum(y * y, axis=1)
        # 0 <= xx+yy+6p^2-2xy < 12p^2 < 2^64.
        for i in range(0, n, 128):
            r = slice(i, i + 128)
            dist = xx[r, None] + yy[None, :] + 6 * p * p - 2 * (x[r] @ y.T)
            table[r] = p * table[r] + dist % p
    keys = table.ravel()
    keys.sort()
    assert np.all(keys[1:] != keys[:-1])
    return {"count": keys.size, "moduli": primes}


def clearances(xyz, bags, axes):
    """Exact shortest distance outside the graph square, for every word.

    A missing pair is indexed by the earlier atom's last bag i and
    the later atom's first bag j. Only the bits in (i,j] can affect it.
    """
    size = len(axes)
    rows = {}
    for width in range(1, size + 1):
        current = {}
        for i in range(size - width + 1):
            j = i + width
            old = sorted(set(bags[i]) - set(bags[i + 1]))
            new = sorted(set(bags[j]) - set(bags[j - 1]))
            assert len(old) == len(new) == 2
            (p, den), (q, other) = [endpoints(xyz[u], reversed(axes[i:j])) for u in new]
            assert den == other
            a, b = [tuple(den * x for x in xyz[u]) for u in old]
            if width > 1:
                prefix_scale = dot(axes[j - 1][0], axes[j - 1][0]) ** 2
                suffix_scale = dot(axes[i][0], axes[i][0]) ** 2
            here = []
            for index, (u, v) in enumerate(zip(p, q, strict=True)):
                best = min(dist2(a, u), dist2(b, u), dist2(a, v), dist2(b, v))
                if width > 1:
                    best = min(
                        best,
                        rows[i][index >> 1] * prefix_scale,
                        rows[i + 1][index % len(rows[i + 1])] * suffix_scale,
                    )
                here.append(best)
            current[i] = here
        rows = current
    return rows[0], (den * SCALE) ** 2


def dist2(a, b):
    d = sub(a, b)
    return dot(d, d)


def flips_for(m, index):
    return tuple(prefix(f"{index:0{2 * m}b}"))[::2]


def screened(m, xyz, bags, axes):
    scores, unit = clearances(xyz, bags, axes)
    optimal = {}
    for index, value in enumerate(scores):
        key = flips_for(m, index)
        if key not in optimal or value > scores[optimal[key]]:
            optimal[key] = index
    assert len(optimal) == 1 << m

    def distance(i):
        return sqrt(scores[i] / unit)

    result = {
        "original": distance(0),
        "least_of_best": min(map(distance, optimal.values())),
        "greatest": max(map(distance, optimal.values())),
        "counts": {},
    }
    at_cut = []
    for ticks in (27, 28, 29, 30):
        valid = [i for i, value in enumerate(scores) if value * 100 >= unit * ticks**2]
        keys = {flips_for(m, i) for i in valid}
        relative = {tuple(f ^ bits[0] for f in bits) for bits in keys}
        result["counts"][str(ticks / 10)] = {
            "shapes": len(valid),
            "first_ring_fixed": len(keys),
            "relative": len(relative),
        }
        if ticks == 29:
            at_cut = valid
    plans = {flips: (index, distance(index)) for flips, index in optimal.items()}
    return result, plans, {index: distance(index) for index in at_cut}


def coordinate_words(m, mol, xyz, bags, axes, pairs, plans, close, export):
    """Independently assemble bags and re-read 3-D records for every hand word."""
    positions = np.array(xyz, dtype=float) / SCALE
    mol.AddConformer(Chem.Conformer(len(xyz)))
    _, initial = cip(mol, positions)
    assert set(initial) == set(range(1, m + 1))
    assert set(initial.values()) <= set("RS")
    by_site = range(1, m + 1)
    ii, jj = np.array(sorted(pairs)).T

    def lengths(q):
        return np.linalg.norm(q[ii] - q[jj], axis=1)

    base = lengths(positions)
    aa, bb = np.array(sorted(set(combinations(range(len(xyz)), 2)) - pairs)).T

    def build(index, best):
        flips = flips_for(m, index)
        selected = list(map(int, f"{index:0{2 * m}b}"))
        q = positions.copy()
        seen = set(bags[0])
        A = np.eye(3)
        t = np.zeros(3)
        for e, (axis, h), bag in zip(selected, axes, bags[1:], strict=True):
            if e:
                a = np.array(axis, dtype=float)
                scale = 2 / np.dot(a, a)
                t = t + A @ a * (scale * h / SCALE)
                A = A @ (np.eye(3) - scale * np.outer(a, a))
            for i in bag:
                point = A @ positions[i] + t
                if i in seen:
                    assert np.max(np.abs(q[i] - point)) < 1e-10
                q[i] = point
                seen.add(i)
        assert np.max(np.abs(lengths(q) - base)) < 1e-10
        assert abs(np.min(np.linalg.norm(q[aa] - q[bb], axis=1)) - best) < 1e-10
        record, letters = cip(mol, q)
        expected = {
            i: ("S" if initial[i] == "R" else "R") if flips[i - 1] else initial[i]
            for i in by_site
        }
        assert letters == expected
        word = "".join(letters[i] for i in by_site)
        return (
            record
            + f">  <CIP>\n{word}\n\n>  <REFLECTIONS>\n{index:0{2 * m}b}\n\n>  <CLEARANCE>\n{best:.10f}\n\n$$$$\n"
        )

    records = [build(*plans[f]) for f in product((0, 1), repeat=m)]
    matches = [build(*args) for args in close]
    if export:
        if matches:
            (export / f"chain-{m}-closest.sdf").write_text("".join(matches))
        (export / f"chain-{m}-hands.sdf").write_text("".join(records))
    return {"original": "".join(initial[i] for i in by_site), "records": len(records)}


def meridians(m):
    """Exhaustively check the dyadic angle construction in units pi/(6*2^(r+1))."""
    r = 2 * m
    unit = 1 << (r + 1)
    right = 3 * unit
    result = {}
    for name, exponents in [
        ("uniform", list(range(1, r + 1))),
        ("hands", [k for i in range(1, m + 1) for k in (i, m + i + 1)]),
    ]:
        centers = [right]
        for k in exponents:
            centers.append(centers[-1] + right + (unit >> k))
        rows = []
        for e in product((0, 1), repeat=r):
            phi = centers[-1]
            for bit, angle in zip(reversed(e), reversed(centers[:-1]), strict=True):
                if bit:
                    phi = 2 * angle - phi
            # Distance depends only on the unsigned circular angle.
            phi = abs((phi + 2 * right) % (4 * right) - 2 * right)
            signs = list(prefix(e))
            parity = (m - sum(signs)) % 2
            digits = [s ^ parity for s in signs]
            assert phi == right + sum(
                (1 - 2 * b) * (unit >> k)
                for k, b in zip(exponents, digits, strict=True)
            )
            rows.append((phi, signs[::2], digits[::2]))
        rows.sort()
        gaps = [b[0] - a[0] for a, b in pairwise(rows)]
        assert len(rows) == 1 << r and min(gaps) == (4 if name == "uniform" else 2)

        # Adjacent hand clusters may share a relative word, but all rows
        # within each cluster have that one relative word.
        def relative(bits):
            return tuple(b ^ bits[0] for b in bits)

        assert all(relative(s) == relative(d) for _, s, d in rows)
        different = min(
            b[0] - a[0] for a, b in pairwise(rows) if relative(a[1]) != relative(b[1])
        )
        if name == "hands":
            assert different == (2 << m) + 2
        result[name] = {
            "all_gap_ticks": min(gaps),
            "relative_hand_gap_ticks": different,
            "ticks_per_pi": 6 * unit,
        }
    return result


def run(m, inputs, export):
    mol, bags = chain(m)
    data = {
        "edges": [[e.GetBeginAtomIdx(), e.GetEndAtomIdx()] for e in mol.GetBonds()],
        "sites": list(range(1, m + 1)),
    }
    if inputs:
        source = json.loads((inputs / f"chain-{m}.json").read_text())
        assert source["edges"] == data["edges"] and source["sites"] == data["sites"]
        data["xyz"] = source["xyz"]
    else:
        data["xyz"] = embed(mol)
    xyz = data["xyz"]
    assert len(xyz) == 4 * m + 5
    if export:
        (export / f"chain-{m}.json").write_text(json.dumps(data, indent=2) + "\n")
    axes, pairs = planes(data, bags)
    item = {
        "atoms": len(xyz),
        "pairs": len(pairs),
        "residues": certificate(m, xyz, axes),
    }
    if m <= 8:
        item["clearance"], plans, valid = screened(m, xyz, bags, axes)
        item["spectrum"] = spectrum(m, xyz, axes, valid)
        item["dyadic"] = meridians(m)
        closest = item["spectrum"]["clearance_2.9"]
        close = []
        if closest:
            for row in closest["pair"]:
                index = int(row["steps"], 2)
                close.append((index, valid[index]))
        item["cip"] = coordinate_words(
            m, mol, xyz, bags, axes, pairs, plans, close, export
        )
    return item


def main():
    if not __debug__:
        raise RuntimeError("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--inputs", type=Path, help="replay on archived grids instead of embedding"
    )
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    print(
        json.dumps(
            {m: run(m, args.inputs, args.export) for m in [2, 5, 8, 12]}, indent=2
        )
    )


if __name__ == "__main__":
    main()
