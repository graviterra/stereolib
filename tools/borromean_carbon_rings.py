"""Identify the cycle sublink of a three-ring hydrocarbon or cyclic diether in a 3D SDF.

This finite diagram recognizer can certify an unlink or Borromean rings.
An unsuccessful search is inconclusive.
"""

import argparse
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd

import numpy as np
from rdkit import Chem

from alkene_ring_linking import edges, embedded
from ring_link_diagram import Irregular, closed_braid, conway, exact_diagram


def polygons(mol):
    """Extract three simple rings and optional exocyclic C=C bridges or carbonyl ends."""
    if mol is None or not mol.GetNumConformers() or not mol.GetConformer().Is3D():
        raise ValueError("3D hydrocarbon required")
    adj = {}
    oxygen = []
    for a in mol.GetAtoms():
        if (
            a.GetAtomicNum() == 1
            and a.GetDegree() == 1
            and a.GetNeighbors()[0].GetAtomicNum() == 6
        ):
            continue
        if (
            a.GetAtomicNum() == 8
            and a.GetDegree() == 2
            and not a.GetFormalCharge()
            and not a.GetNumRadicalElectrons()
            and a.GetTotalValence() == 2
            and all(n.GetAtomicNum() == 6 for n in a.GetNeighbors())
            and all(b.GetBondType() == Chem.BondType.SINGLE for b in a.GetBonds())
        ):
            adj[a.GetIdx()] = []
            continue
        if (
            a.GetAtomicNum() == 8
            and a.GetDegree() == 1
            and a.GetFormalCharge() == 0
            and not a.GetNumRadicalElectrons()
            and a.GetNeighbors()[0].GetAtomicNum() == 6
            and a.GetBonds()[0].GetBondType() == Chem.BondType.DOUBLE
        ):
            oxygen.append((a.GetIdx(), a.GetNeighbors()[0].GetIdx()))
            continue
        if (
            a.GetAtomicNum() != 6
            or a.GetTotalValence() != 4
            or a.GetFormalCharge()
            or a.GetNumRadicalElectrons()
        ):
            raise ValueError("expected neutral saturated carbon rings")
        adj[a.GetIdx()] = []
    bridges = []
    for bond in mol.GetBonds():
        i, j = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        if i not in adj or j not in adj:
            continue
        if bond.GetBondType() == Chem.BondType.SINGLE:
            adj[i].append(j)
            adj[j].append(i)
        elif bond.GetBondType() == Chem.BondType.DOUBLE:
            bridges.append((i, j))
        else:
            raise ValueError("unexpected bond order")
    if any(len(row) != 2 for row in adj.values()):
        raise ValueError("removing exocyclic bonds must leave cycles")
    cycles = []
    remain = set(adj)
    while remain:
        start = min(remain)
        row = [start]
        prev, cur = start, min(adj[start])
        while cur != start:
            row.append(cur)
            a, b = adj[cur]
            prev, cur = cur, a if prev == b else b
        cycles.append(tuple(row))
        remain.difference_update(row)
    if len(cycles) != 3:
        raise ValueError("expected exactly three cycles")
    which = {i: k for k, cyc in enumerate(cycles) for i in cyc}
    if oxygen and (
        bridges
        or sorted(sum(which[a] == i for _, a in oxygen) for i in range(3)) != [1, 1, 2]
    ):
        raise ValueError("expected two cyclic monoketones and a cyclic diketone")
    pairs = {tuple(sorted((which[i], which[j]))) for i, j in bridges}
    if bridges and (
        len(bridges) != 2 or len(pairs) != 2 or any(i == j for i, j in pairs)
    ):
        raise ValueError("expected either separate cycles or two inter-ring bridges")
    xyz = [
        tuple(round(1_000_000 * float(v)) for v in pt)
        for pt in mol.GetConformer().GetPositions()
    ]
    embedded(
        xyz, [*(edge for ring in cycles for edge in edges(ring)), *bridges, *oxygen]
    )
    return xyz, tuple(cycles), tuple(bridges)


def normalized(rows):
    keys = {}
    return tuple(
        tuple((keys.setdefault(k, len(keys)), h, s) for k, h, s in row) for row in rows
    )


@lru_cache(maxsize=1)
def borromean_words():
    """All traversals, component orders, starting vertices and reflections of the six-crossing reference."""
    out = {}
    for mirror in (-1, 1):
        base = closed_braid(3, (mirror, -2 * mirror) * 3)
        members = {
            k: tuple(i for i, row in enumerate(base) if any(e[0] == k for e in row))
            for k in range(1, 7)
        }
        for rev in product((False, True), repeat=3):
            variants = []
            for i, row in enumerate(base):
                w = tuple(
                    (k, h, -s if rev[members[k][0]] != rev[members[k][1]] else s)
                    for k, h, s in (reversed(row) if rev[i] else row)
                )
                variants.append([w[t:] + w[:t] for t in range(len(w))])
            for triple in product(*variants):
                for perm in permutations(triple):
                    order = tuple(triple.index(row) for row in perm)
                    parity = sum(
                        order[a] > order[b] for a, b in combinations(range(3), 2)
                    )
                    value = -1 if (sum(rev) + parity) % 2 == 0 else 1
                    key = normalized(perm)
                    if out.setdefault(key, value) != value:
                        raise ArithmeticError(
                            "inconsistent triple sign across diagram symmetries"
                        )
    return out


def diagram_moves(words):
    """Removable crossing IDs from monogon or bigon faces of the planar diagram.

    Half-edges are (crossing, overpass, outgoing). Each crossing sign fixes
    its cyclic rotation. Following the rotation after crossing an edge traces
    a face of the connected projection component on the sphere. Other
    projection components are split and can first be moved away.
    """
    across, rotate, occurrences = {}, {}, {}
    for ri, row in enumerate(words):
        for idx, ((k, o, sgn), (j, p, _)) in enumerate(zip(row, row[1:] + row[:1])):
            occurrences[k, o] = (ri, idx)
            outgoing, incoming = (k, o, True), (j, p, False)
            across[outgoing], across[incoming] = incoming, outgoing
            if o:
                around = (
                    (k, True, True),
                    (k, False, sgn > 0),
                    (k, True, False),
                    (k, False, sgn < 0),
                )
                rotate.update(zip(around, around[1:] + around[:1]))
    seen = set()
    for port in across:
        if port in seen:
            continue
        face = []
        while port not in seen:
            face.append(port)
            seen.add(port)
            port = rotate[across[port]]
        if len(face) == 1:
            yield ("I", (face[0][0],)), remove(words, {face[0][0]})
        elif len(face) == 2 and face[0][0] != face[1][0]:
            # Along each side of the bigon both endpoints are over, or both under.
            if all(q[1] == across[q][1] for q in face):
                ids = tuple(sorted(q[0] for q in face))
                yield ("II", ids), remove(words, set(ids))
        elif len(face) == 3 and len({q[0] for q in face}) == 3:
            # A level ordering of the three sides permits Reidemeister III.
            # Each crossing participates in exactly two of the endpoint swaps.
            sides = [(q, across[q]) for q in face]
            if sorted(int(a[1]) + int(b[1]) for a, b in sides) != [0, 1, 2]:
                continue
            changed = [list(row) for row in words]
            for a, b in sides:
                i, u = occurrences[a[:2]]
                j, v = occurrences[b[:2]]
                assert i == j
                changed[i][u], changed[i][v] = changed[i][v], changed[i][u]
            yield ("III", tuple(q[0] for q in face)), tuple(map(tuple, changed))


def remove(words, ids):
    return tuple(tuple(e for e in row if e[0] not in ids) for row in words)


def simplify(words, limit=256):
    """Search boundedly for a diagram certificate. Failed search is inconclusive."""
    from heapq import heappush, heappop

    queue = [(sum(map(len, words)), 0, words, ())]
    seen = {words}
    while queue and len(seen) <= limit:
        _, depth, w, path = heappop(queue)
        if classify(w):
            return w, path
        for move, trial in diagram_moves(w):
            if trial in seen:
                continue
            seen.add(trial)
            heappush(queue, (sum(map(len, trial)), depth + 1, trial, path + (move,)))
    return None


def classify(words):
    if all(not w for w in words):
        return "unlink"
    if (
        len(words) == 3
        and all(len(w) == 4 for w in words)
        and normalized(words) in borromean_words()
    ):
        return "Borromean"
    return None


def certify(xyz, cycles, radius=5):
    """Floating point proposes views. Only exact signed diagrams can return a certificate."""
    seg = tuple(edge for ring in cycles for edge in edges(ring))
    a, b = np.array(seg).T
    i, j = np.array(
        [
            (i, j)
            for i, j in combinations(range(len(seg)), 2)
            if not set(seg[i]) & set(seg[j])
        ]
    ).T
    p = np.array(xyz, dtype=float)
    u, w = p[b] - p[a], p[a[j]] - p[a[i]]
    mat = np.array([np.cross(u[i], u[j]), np.cross(w, u[j]), np.cross(w, u[i])])
    for n in range(1, radius + 1):
        for view in product(range(-n, n + 1), range(-n, n + 1), range(n + 1)):
            if max(map(abs, view)) != n or gcd(*view) != 1:
                continue
            d, t, s = mat @ view
            count = np.count_nonzero(
                (t * d > 0) & ((t - d) * d < 0) & (s * d > 0) & ((s - d) * d < 0)
            )
            if count > 14:
                continue
            try:
                words = exact_diagram(xyz, cycles, view)
            except Irregular:
                continue
            proof = simplify(words)
            if proof is not None:
                return classify(proof[0]), view, words
    raise ValueError("no matching regular diagram in the searched views")


def chemical_frames(xyz, cycles, bridges):
    """Order the rings end–middle–end and choose directions from intrinsic chemical data.

    The middle ring follows its shorter arc from the first bridge to the second.
    Each terminal follows the arm paired on the same alkene side as the forward
    middle arm. Either ordering of the two ends gives the same triple invariant.
    """
    from alkene_ring_linking import same_side

    if len(bridges) != 2:
        raise ValueError("two exocyclic bridges required")
    where = {i: k for k, row in enumerate(cycles) for i in row}
    (mid,) = set(where[i] for i in bridges[0]) & set(where[i] for i in bridges[1])
    ends = [(a, b) if where[b] == mid else (b, a) for a, b in bridges]
    (outer_a, hub_a), (outer_b, hub_b) = ends

    def start(row, vertex):
        i = row.index(vertex)
        return row[i:] + row[:i]

    def rev(row):
        return (row[0],) + row[:0:-1]

    middle = start(cycles[mid], hub_a)
    distance = middle.index(hub_b)
    if 2 * distance == len(middle):
        raise ValueError("middle hubs are antipodal")
    if 2 * distance > len(middle):
        middle = rev(middle)

    def terminal(outer, hub):
        terminal_ring = start(cycles[where[outer]], outer)
        return (
            terminal_ring
            if same_side(xyz, start(middle, hub), terminal_ring)
            else rev(terminal_ring)
        )

    return (terminal(outer_a, hub_a), middle, terminal(outer_b, hub_b))


def chemical_triple(xyz, cycles, bridges):
    frames = chemical_frames(xyz, cycles, bridges)
    name, view, words = certify(xyz, frames)
    from brunnian_braid import diagram_mu123

    mu = diagram_mu123(words)
    simple, _ = simplify(words)
    expected = 0 if name == "unlink" else borromean_words()[normalized(simple)]
    if mu != expected:
        raise ArithmeticError("raw longitude disagrees with reduced reference diagram")
    return mu, view


def raw_chemical_triple(
    xyz,
    cycles,
    bridges,
    views=((1, 1, 1), (-1, -1, 1), (2, 1, 3), (1, 2, 5), (3, 5, 7)),
):
    """Read any algebraically split three-ring diagram with these valid chemical frames.

    The numeric reading does not require the recognition of any link type. A
    zero coefficient can occur for a nontrivial link. The supplied directions
    must include a regular projection. Nonzero pairwise linking is refused.
    """
    from brunnian_braid import diagram_mu123

    frames = chemical_frames(xyz, cycles, bridges)
    for view in views:
        try:
            words = exact_diagram(xyz, frames, view)
        except Irregular:
            continue
        return diagram_mu123(words), view
    raise ValueError("no regular projection in the supplied directions")


def ether_graph_triple(xyz, elements, bonds, *, reverse_ends=False):
    """Read only an embedded element-labelled heavy-atom graph, without bond orders or alkene frames.

    Remove the two graph bridges. Each terminal cycle has one O adjacent to its
    former hub. Direct the first terminal away from its O and the last toward
    its O. Both choices reverse when the chain ends are interchanged.
    """
    from brunnian_braid import diagram_mu123

    bonds = {tuple(sorted(edge)) for edge in bonds}
    if (
        len(xyz) != len(elements)
        or elements.count(8) != 2
        or any(z not in (6, 8) for z in elements)
    ):
        raise ValueError("expected a heavy-atom graph containing two ether oxygens")
    adj = {i: set() for i in range(len(elements))}
    for u, v in bonds:
        if u == v or u not in adj or v not in adj:
            raise ValueError("invalid edge")
        adj[u].add(v)
        adj[v].add(u)

    def reached(start, skip):
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u] - seen:
                if tuple(sorted((u, v))) not in skip:
                    stack.append(v)
                    seen.add(v)
        return seen

    if len(reached(0, set())) != len(adj):
        raise ValueError("expected a connected graph")
    br = [e for e in sorted(bonds) if e[1] not in reached(e[0], {e})]
    if len(br) != 2:
        raise ValueError("expected two cut edges")
    for u, v in br:
        adj[u].remove(v)
        adj[v].remove(u)
    if any(len(neighbors) != 2 for neighbors in adj.values()):
        raise ValueError("expected three simple cycles")
    if reverse_ends:
        br.reverse()
    a, b = br[0]
    if reached(a, set()).intersection(br[1]):
        a, b = b, a
    middle = reached(b, set())
    c, d = br[1]
    if c not in middle:
        c, d = d, c
    if c == b or c not in middle or d in middle or a in middle:
        raise ValueError("invalid middle ring hubs")

    def walk(start, following):
        row = [start]
        prev, cur = start, following
        while cur != start:
            row.append(cur)
            (nxt,) = adj[cur] - {prev}
            prev, cur = cur, nxt
        return tuple(row)

    def terminal(q, toward):
        if (
            sum(elements[v] == 8 for v in reached(q, set())) != 1
            or sum(elements[v] == 8 for v in adj[q]) != 1
        ):
            raise ValueError("expected one ether oxygen adjacent to each terminal hub")
        (follow,) = (v for v in adj[q] if (elements[v] == 8) == toward)
        return walk(q, follow)

    mid = walk(b, min(adj[b]))
    dist = mid.index(c)
    if 2 * dist == len(mid):
        raise ValueError("ambiguous middle arc")
    if 2 * dist > len(mid):
        mid = (mid[0],) + mid[:0:-1]
    rings = (terminal(a, False), mid, terminal(d, True))
    embedded(xyz, bonds)
    for view in ((1, 1, 1), (-1, -1, 1), (2, 1, 3), (1, 2, 5), (3, 5, 7)):
        try:
            words = exact_diagram(xyz, rings, view)
        except Irregular:
            continue
        return diagram_mu123(words)
    raise ValueError("no regular projection")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdf", nargs="+")
    parser.add_argument(
        "--number-only",
        action="store_true",
        help="compute the triple number without matching a reference link",
    )
    args = parser.parse_args()
    for path in args.sdf:
        for m in Chem.SDMolSupplier(path, removeHs=False):
            coords, rings, bridges = polygons(m)
            if args.number_only:
                print(path, raw_chemical_triple(coords, rings, bridges))
                continue
            name, view, words = certify(coords, rings)
            mu = chemical_triple(coords, rings, bridges)[0] if bridges else None
            print(
                path,
                name,
                view,
                "Conway",
                conway(simplify(words)[0]),
                "chemical triple",
                mu,
            )
