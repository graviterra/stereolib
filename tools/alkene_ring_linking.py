"""Measure ring linking oriented by the central alkene of two carbocycles from a 3D SDF.

Coordinates are rounded to millionths of an angstrom. All subsequent geometric
predicates are integer calculations on that polygonal embedding.
"""
import argparse
from dataclasses import asdict, dataclass
from itertools import chain, combinations, product
import json
from math import isfinite

from rdkit import Chem


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def det2(a, b):
    return a[0]*b[1]-a[1]*b[0]


def edges(cycle):
    return zip(cycle, cycle[1:]+cycle[:1], strict=True)


def intersects(a, b, c, d):
    """Intersection of closed, nonzero 3D segments."""
    u, v, w = sub(b, a), sub(d, c), sub(c, a)
    normal = cross(u, v)
    if not any(normal):
        if any(cross(w, u)):
            return False
        i = next(i for i in range(3) if u[i])
        return max(min(a[i], b[i]), min(c[i], d[i])) <= min(max(a[i], b[i]), max(c[i], d[i]))
    den = dot(normal, normal)
    return (dot(w, normal) == 0 and 0 <= dot(cross(w, v), normal) <= den
            and 0 <= dot(cross(w, u), normal) <= den)


def embedded(xyz, segments):
    for a, b in segments:
        if xyz[a] == xyz[b]:
            raise ValueError("zero-length carbon bond")
    for (a, b), (c, d) in combinations(segments, 2):
        common = {a, b} & {c, d}
        if common:
            h, = common
            u = sub(xyz[b if h == a else a], xyz[h])
            v = sub(xyz[d if h == c else c], xyz[h])
            if not any(cross(u, v)) and dot(u, v) > 0:
                raise ValueError("overlapping incident carbon bonds")
        elif intersects(xyz[a], xyz[b], xyz[c], xyz[d]):
            raise ValueError("intersecting carbon bonds")


class SingularProjection(ValueError):
    pass


def crossing_sum(left, right, shear):
    """Twice the oriented linking number; positive means a right-handed link."""
    def project(p):
        return (p[0]+shear[0]*p[2], p[1]+shear[1]*p[2], p[2])
    left, right = [tuple(map(project, ring)) for ring in (left, right)]
    total = 0
    for (a, b), (c, d) in product(edges(left), edges(right)):
        u, v, w = sub(b, a), sub(d, c), sub(c, a)
        den = det2(u, v)
        if not den:
            if not det2(w, u) and not det2(w, v) and all(
                max(min(a[i], b[i]), min(c[i], d[i])) <= min(max(a[i], b[i]), max(c[i], d[i]))
                for i in (0, 1)
            ):
                raise SingularProjection("overlapping collinear projected bonds")
            continue
        t, s = det2(w, v), det2(w, u)
        orient = 1 if den > 0 else -1
        den, t, s = abs(den), t*orient, s*orient
        if not (0 <= t <= den and 0 <= s <= den):
            continue
        if t in (0, den) or s in (0, den):
            raise SingularProjection("projected crossing at a carbon")
        height = (a[2]-c[2])*den + t*u[2]-s*v[2]
        if not height:
            raise ValueError("intersecting rings")
        total += orient if height > 0 else -orient
    if total % 2:
        raise ValueError("odd crossing sum for two closed rings")
    return total


def same_side(xyz, left, right):
    p, q = left[0], right[0]
    axis = sub(xyz[q], xyz[p])
    signs = []
    for a, b in product((left[1], left[-1]), (right[1], right[-1])):
        u, v = sub(xyz[a], xyz[p]), sub(xyz[b], xyz[q])
        value = dot(u, v)*dot(axis, axis)-dot(u, axis)*dot(v, axis)
        if value == 0:
            raise ValueError("undefined alkene matching")
        signs.append(value > 0)
    if signs != [signs[0], not signs[0], not signs[0], signs[0]]:
        raise ValueError("inconsistent alkene carrier matching")
    return signs[0]


def rings(mol):
    """Find the two rings by cutting the unique inter-ring double bond."""
    adj = {}
    for a in mol.GetAtoms():
        if a.GetFormalCharge() or a.GetNumRadicalElectrons() or a.GetAtomMapNum():
            raise ValueError("expected an unmapped neutral closed-shell hydrocarbon")
        if a.GetAtomicNum() == 1 and a.GetDegree() == 1 and a.GetNeighbors()[0].GetAtomicNum() == 6:
            continue
        if a.GetAtomicNum() != 6 or a.GetTotalValence() != 4:
            raise ValueError("expected tetravalent carbon")
        adj[a.GetIdx()] = []
    axes = []
    for b in mol.GetBonds():
        p, q = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
        if p not in adj or q not in adj:
            continue
        if b.GetBondType() == Chem.BondType.DOUBLE:
            axes.append((p, q))
        elif b.GetBondType() == Chem.BondType.SINGLE:
            adj[p].append(q)
            adj[q].append(p)
        else:
            raise ValueError("unsupported bond order")
    if len(axes) != 1 or any(len(ns) != 2 for ns in adj.values()):
        raise ValueError("expected two simple rings joined by their sole C=C")
    def walk(h):
        path = [h]
        prev, cur = h, min(adj[h])
        while cur != h:
            path.append(cur)
            a, b = adj[cur]
            prev, cur = cur, (a if prev == b else b)
        return tuple(path)
    left, right = map(walk, axes[0])
    if set(left) & set(right) or set(left+right) != set(adj):
        raise ValueError("expected exactly two disjoint carbon cycles")
    return left, right


@dataclass(frozen=True)
class Reading:
    ring_sizes: tuple
    signed_link: int


def read(mol):
    if not mol.GetNumConformers() or not mol.GetConformer().Is3D():
        raise ValueError("a 3D conformer is required")
    pos = mol.GetConformer().GetPositions()
    if not all(isfinite(float(v)) for row in pos for v in row):
        raise ValueError("nonfinite coordinates")
    xyz = [tuple(round(float(v)*1_000_000) for v in row) for row in pos]
    left, right = rings(mol)
    embedded(xyz, [*edges(left), *edges(right), (left[0], right[0])])
    matching = same_side(xyz, left, right)
    # In this one-parameter family, each non-collinear endpoint/edge
    # triple has at most two bad k (its projection determinant is quadratic).
    # Collinear disjoint segments remain disjoint unless their line collapses.
    m, n = len(left), len(right)
    trials = ((k, k*k) for k in range(8*m*n + 2*(m+n) + 1))
    for a, b in chain(((0, 0), (1, 2), (-2, 3)), trials):
        try:
            twice = crossing_sum(tuple(xyz[i] for i in left), tuple(xyz[i] for i in right), (a, b))
        except SingularProjection:
            continue
        return Reading(tuple(sorted((len(left), len(right)))), (twice if matching else -twice)//2)
    raise ValueError("no regular projection found")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdf", nargs="+")
    args = parser.parse_args()
    for path in args.sdf:
        for i, molecule in enumerate(Chem.SDMolSupplier(path, removeHs=False), 1):
            try:
                if molecule is None:
                    raise ValueError("invalid molecule")
                print(json.dumps({"source": path, "record": i, **asdict(read(molecule))}))
            except ValueError as exc:
                parser.exit(1, f"{path}, record {i}: {exc}\n")
