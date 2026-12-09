"""Certify the type of two carbon polygons by an exact regular link diagram.

The reference comparison is diagram isomorphism on the projection sphere.
Crossing labels, traversal starts and directions, and component order are
arbitrary. Both over/under information and oriented crossing signs are kept.
An unsuccessful search does not decide the link type. The identification
concerns the carbon polygon pair after any connecting bond is removed. A clear
projection of the connecting bond is an extra check, not a graph-isotopy decision.
"""
import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import gcd
from operator import index

import numpy as np
from rdkit import Chem

from alkene_ring_linking import cross, dot, edges, rings, sub


class Irregular(ValueError):
    """The chosen view does not give a regular diagram."""


def molecular_polygons(mol):
    """Coordinates rounded to millionths of an angstrom, exact for deposited four-decimal SDFs."""
    if not mol.GetNumConformers() or not mol.GetConformer().Is3D():
        raise ValueError("expected 3D coordinates")
    if len(Chem.GetMolFrags(mol)) == 1:
        first, second = rings(mol)
        bridge = (first[0], second[0])
    else:
        cycles = []
        for atoms in Chem.GetMolFrags(mol):
            heavy = [mol.GetAtomWithIdx(i) for i in atoms if mol.GetAtomWithIdx(i).GetAtomicNum() != 1]
            if any(a.GetFormalCharge() or a.GetNumRadicalElectrons() or
                   (a.GetAtomicNum() == 6 and a.GetTotalValence() != 4) for a in heavy):
                raise ValueError("expected a neutral saturated cycloalkanone")
            oxy = [a for a in heavy if a.GetAtomicNum() == 8]
            if len(oxy) != 1 or oxy[0].GetDegree() != 1 or oxy[0].GetBonds()[0].GetBondType() != Chem.BondType.DOUBLE:
                raise ValueError("expected a monocyclic ketone in each component")
            adj = {a.GetIdx(): sorted(b.GetIdx() for b in a.GetNeighbors() if b.GetAtomicNum() == 6)
                   for a in heavy if a.GetAtomicNum() == 6}
            if any(mol.GetBondBetweenAtoms(i, j).GetBondType() != Chem.BondType.SINGLE
                   for i, ns in adj.items() for j in ns):
                raise ValueError("expected single bonds along a ketone ring")
            if len(adj) != len(heavy)-1 or any(len(ns) != 2 for ns in adj.values()):
                raise ValueError("expected one unbranched carbon cycle")
            h = oxy[0].GetNeighbors()[0].GetIdx()
            if h not in adj:
                raise ValueError("unexpected carbonyl")
            row = [h]
            prev, cur = h, adj[h][0]
            while cur != h:
                row.append(cur)
                a, b = adj[cur]
                prev, cur = cur, a if prev == b else b
            if len(row) != len(adj):
                raise ValueError("unexpected carbon skeleton")
            cycles.append(row)
        if len(cycles) != 2:
            raise ValueError("expected two ketone components")
        first, second = cycles
        bridge = None
    # RDKit coordinates are doubles; certify the explicitly rounded input.
    xyz = [tuple(round(float(a)*1_000_000) for a in p) for p in mol.GetConformer().GetPositions()]
    return xyz, (tuple(first), tuple(second)), bridge


def _segments(cycles, bridge):
    seg = [(a, b, i) for i, ring in enumerate(cycles) for a, b in edges(ring)]
    if bridge is not None:
        seg.append((*bridge, len(cycles)))
    return seg


def exact_diagram(xyz, cycles, view, bridge=None):
    """Return one cyclic word (crossing id, over, sign) per ring from an integer view.

    Passing a bridge additionally requires its entire projection to miss every
    nonincident ring edge. The word specifies the two rings after bridge deletion.
    """
    # Promote fixed-width integer scalars before taking products. On a molecular
    # grid the height and rational crossing numerators can exceed 64 bits.
    def integer_triple(row):
        if len(row) != 3:
            raise ValueError("expected integer 3D coordinates and view")
        try:
            return tuple(index(v) for v in row)
        except TypeError as exc:
            raise ValueError("expected integer 3D coordinates and view") from exc

    view = integer_triple(view)
    xyz = [integer_triple(p) for p in xyz]
    if not any(view):
        raise ValueError("nonzero 3D view required")
    ex = cross(view, (1, 0, 0) if view[1] or view[2] else (0, 1, 0))
    ey = cross(view, ex)
    coord = [(dot(ex, p), dot(ey, p), dot(view, p)) for p in xyz]
    def det(u, v):
        return u[0]*v[1]-u[1]*v[0]

    seg = _segments(cycles, bridge)
    if any(coord[a][:2] == coord[b][:2] for a, b, _ in seg):
        raise Irregular("collapsed projected edge")
    events = [[] for _ in seg]
    locations = set()
    for (i, (a, b, k)), (j, (c, d, l)) in combinations(enumerate(seg), 2):
        A, B, C, D = (coord[v] for v in (a, b, c, d))
        u, v, w = sub(B, A), sub(D, C), sub(C, A)
        den = det(u, v)
        common = {a, b} & {c, d}
        if common:
            if not den:
                if len(common) != 1:
                    raise Irregular("coincident edges")
                h, = common
                p = coord[b if h == a else a]
                q = coord[d if h == c else c]
                # Opposite nonzero rays describe a straight-through vertex,
                # which has a regular projection. Equal rays overlap.
                if sum((p[k]-coord[h][k])*(q[k]-coord[h][k]) for k in (0, 1)) >= 0:
                    raise Irregular("overlapping incident edges")
            continue
        if not den:
            if not det(w, u) and all(max(min(A[h], B[h]), min(C[h], D[h])) <=
                                     min(max(A[h], B[h]), max(C[h], D[h])) for h in (0, 1)):
                raise Irregular("overlapping projected edges")
            continue
        sign = 1 if den > 0 else -1
        t, s = det(w, v)*sign, det(w, u)*sign
        den = abs(den)
        if not (0 <= t <= den and 0 <= s <= den):
            continue
        if t in (0, den) or s in (0, den):
            raise Irregular("crossing at a projected vertex")
        ht = (A[2]-C[2])*den + t*u[2]-s*v[2]
        point = (Fraction(A[0]*den+t*u[0], den), Fraction(A[1]*den+t*u[1], den))
        if not ht:
            raise ValueError("spatial edges intersect")
        if point in locations:
            raise Irregular("multiple crossing in projection")
        locations.add(point)
        if k == len(cycles) or l == len(cycles):
            raise Irregular("bridge is not clear in this view")
        idx = len(locations)
        crossing_sign = sign if ht > 0 else -sign
        events[i].append((Fraction(t, den), (idx, ht > 0, crossing_sign)))
        events[j].append((Fraction(s, den), (idx, ht < 0, crossing_sign)))
    return tuple(tuple(e for (_, _, which), evs in zip(seg, events, strict=True) if which == k
                       for _, e in sorted(evs)) for k in range(len(cycles)))


def canonical(words):
    """Unoriented signed Gauss words, preserving crossing handedness.

    In a connected projected diagram these data reconstruct the planarized
    graph with its cyclic order of four half-edges at each vertex. Indeed the
    words supply the incoming and outgoing half-edges on the two branches;
    over/under and sign fix the order around their crossing. The resulting
    rotation system specifies the diagram on an oriented sphere, with no
    distinguished exterior face. Thus equality to a reference is sufficient
    for link equivalence. The crossing-free case here is two simple disjoint
    projected polygons and hence the unlink.
    """
    if len(words) != 2:
        raise ValueError("expected two component words")
    incident = {}
    for j, word in enumerate(words):
        for idx, _, _ in word:
            incident.setdefault(idx, []).append(j)
    if any(len(js) != 2 for js in incident.values()):
        raise ValueError("each crossing must be encountered twice")
    classes = []
    for reverse in product((False, True), repeat=2):
        variants = []
        for i, word in enumerate(words):
            w = tuple((idx, over, -s if reverse[incident[idx][0]] != reverse[incident[idx][1]] else s)
                      for idx, over, s in (reversed(word) if reverse[i] else word))
            variants.append([w[k:]+w[:k] for k in range(len(w))] or [()])
        for rows in product(*variants):
            for ordered in permutations(rows):
                rename = {}
                classes.append(tuple(tuple((rename.setdefault(idx, len(rename)+1), ov, s)
                                           for idx, ov, s in row) for row in ordered))
    return min(classes)


def closed_braid(strands, braid):
    """Gauss words of a standard oriented braid closure, all strands pointing down."""
    order = list(range(strands))
    paths = [[] for _ in order]
    for i, generator in enumerate(braid, 1):
        k = abs(generator)-1
        if not 0 <= k < strands-1:
            raise ValueError("bad braid generator")
        a, b = order[k:k+2]
        s = 1 if generator > 0 else -1
        paths[a].append((i, s == 1, s))
        paths[b].append((i, s == -1, s))
        order[k], order[k+1] = b, a
    seen = set()
    out = []
    for a in range(strands):
        if a in seen:
            continue
        row = []
        while a not in seen:
            seen.add(a)
            row.extend(paths[a])
            a = order.index(a)
        out.append(tuple(row))
    return tuple(out)


@lru_cache(maxsize=1)
def references():
    # Whitehead is Knot Atlas L5a1 (up to mirror). Braid representative
    # https://doi.org/10.1007/JHEP07(2014)063 , Table 1. Closure convention for
    # sigma_1 is immaterial when reporting the undecorated name up to mirror.
    out = {}
    for name, strands, word in (("unlink", 2, ()), ("Hopf", 2, (1, 1)),
                                ("Solomon", 2, (1,)*4), ("Whitehead", 3, (1, -2, 1, -2, 1))):
        for factor in (1, -1):
            out[canonical(closed_braid(strands, tuple(factor*i for i in word)))] = name
    return out


def conway(words):
    """Conway coefficients in ascending degree, using the oriented skein relation.

    On a descending diagram each crossing is first encountered on its overpass.
    Such a diagram is an unlink. Changing the first bad crossing decreases the
    bad count. Oriented smoothing decreases the total number of crossings.
    Suitable for the short diagrams certified here.
    """
    @lru_cache(maxsize=4096)
    def descend(rows):
        visits = set()
        for row in rows:
            for idx, over, sign in row:
                if idx not in visits and not over:
                    break
                visits.add(idx)
            else:
                continue
            break
        else:
            return (1,) if len(rows) == 1 else (0,)

        switched = tuple(tuple((k, not up, -sgn) if k == idx else (k, up, sgn)
                               for k, up, sgn in r) for r in rows)
        hits = [(i, j) for i, r in enumerate(rows) for j, e in enumerate(r) if e[0] == idx]
        (a, i), (b, j) = hits
        smoothed = [r for k, r in enumerate(rows) if k not in (a, b)]
        if a == b:
            smoothed.extend((rows[a][i+1:j], rows[a][j+1:]+rows[a][:i]))
        else:
            smoothed.append(rows[a][i+1:]+rows[a][:i]+rows[b][j+1:]+rows[b][:j])
        other, smoothing = descend(switched), descend(tuple(smoothed))
        coeff = list(other) + [0]*(len(smoothing)+1-len(other))
        for k, c in enumerate(smoothing):
            coeff[k+1] += sign*c
        while len(coeff) > 1 and not coeff[-1]:
            coeff.pop()
        return tuple(coeff)
    return descend(words)


def orientations(words):
    """All independent orientations. A reversal changes only the mixed crossing signs."""
    mixed = set(e[0] for e in words[0]) & set(e[0] for e in words[1])
    for u, v in product((False, True), repeat=2):
        yield tuple(tuple((k, o, -s if k in mixed and u != v else s)
                          for k, o, s in (reversed(w) if rev else w))
                    for w, rev in zip(words, (u, v), strict=True))


@dataclass(frozen=True)
class Certificate:
    link_type_up_to_mirror: str
    view: tuple
    words: tuple
    bridge_clear: bool
    conway_over_orientations: tuple


def identify(xyz, cycles, *, bridge=None, radius=4, target=None):
    """Find a simple reference diagram. Floating point proposes directions only."""
    if len(cycles) != 2 or any(len(c) < 3 or len(set(c)) != len(c) for c in cycles) or set(cycles[0]) & set(cycles[1]):
        raise ValueError("expected two vertex-disjoint simple polygons")
    seg = _segments(cycles, bridge)
    pos = np.array(xyz, dtype=float)
    a, b, colors = np.asarray(seg).T
    i, j = np.array([(i, j) for i, j in combinations(range(len(seg)), 2)
                     if not {a[i], b[i]} & {a[j], b[j]}]).T
    u = pos[b]-pos[a]
    w = pos[a[j]]-pos[a[i]]
    mat = np.array([np.cross(u[i], u[j]), np.cross(w, u[j]), np.cross(w, u[i])])
    for n in range(1, radius+1):
        for view in product(range(-n, n+1), range(-n, n+1), range(n+1)):
            if max(map(abs, view)) != n or gcd(*view) != 1:
                continue
            d, t, s = mat @ view
            xy = (t*d > 0) & ((t-d)*d < 0) & (s*d > 0) & ((s-d)*d < 0)
            if np.count_nonzero(xy) not in (0, 2, 4, 5) or np.any((colors[i[xy]] == 2) | (colors[j[xy]] == 2)):
                continue
            try:
                words = exact_diagram(xyz, cycles, view, bridge)
            except Irregular:
                continue
            if sum(map(len, words)) > 10:  # guard against accidental float undercount
                continue
            name = references().get(canonical(words))
            if name and (target is None or target == name):
                return Certificate(name, view, words, bridge is not None,
                                   tuple(sorted({conway(w) for w in orientations(words)})))
    raise ValueError(f"no matching certified diagram in search radius {radius}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdf", nargs="+")
    parser.add_argument("--clear-bridge", action="store_true", help="require an unobscured inter-ring bridge when present")
    parser.add_argument("--radius", type=int, default=4, help="largest primitive integer viewing-vector component")
    args = parser.parse_args()
    for filename in args.sdf:
        for no, mol in enumerate(Chem.SDMolSupplier(filename, removeHs=False), 1):
            try:
                if mol is None:
                    raise ValueError("invalid SDF")
                xyz, cycles, bridge = molecular_polygons(mol)
                cert = identify(xyz, cycles, bridge=bridge if args.clear_bridge else None, radius=args.radius)
                print(json.dumps(dict(source=filename, record=no, **asdict(cert))))
            except ValueError as exc:
                parser.exit(1, f"{filename}, record {no}: {exc}\n")
