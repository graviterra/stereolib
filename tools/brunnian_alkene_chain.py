"""Polygonal realizations and isotope-free orientation frames for chains of exocyclic alkenes.

These graphs impose no bond-angle, steric or energy bounds. Each interior
ring has two distinct hubs. Its shorter carbon arc defines a direction after
an endpoint of the chain is chosen. Terminal directions are supplied by the
same-side pairing at the adjacent alkenes. See brunnian_braid for the Milnor
convention and conditions for an integer closed-link invariant.
"""

import argparse
from math import isfinite
from pathlib import Path

from alkene_ring_linking import cross, dot, edges, embedded, same_side, sub
from brunnian_braid import brunnian_family, diagram_milnor, power
from rdkit import Chem
from ring_link_diagram import Irregular, exact_diagram


def draw(n, capacity, k, *, all_e=False):
    """Equal rings of capacity*len(brunnian_family(n))+12 carbons."""
    if any(type(v) is not int for v in (n, capacity, k)) or n < 3 or capacity < abs(k):
        raise ValueError("require n >= 3 and capacity >= |k|")
    base = brunnian_family(n)
    w = power(base, k)
    slots = (*w, *(0 for _ in range(len(base) * capacity - len(w))))
    paths, hubs = [], {}
    for j in range(n):
        lane, z = j, 0
        row = [(4 * j, 0, 0)]
        for t, g in enumerate(slots, 1):
            a = abs(g) - 1
            active = g and lane in (a, a + 1)
            h = (1 if (lane == a) == (g > 0) else -1) if active else 0
            if active:
                lane = 2 * a + 1 - lane
            z = 2 * h - z
            row.append((4 * lane, 4 * t, z))
        assert lane == j
        top = 4 * len(slots) + 4 + 2 * (n - 1 - j)
        bottom = -8 * n - 4 - 2 * (n - 1 - j)
        outer = 8 * n + 8 * (n - j)
        row.extend(((4 * j, 4 * len(slots) + 2, 0), (4 * j, top, -4), (outer, top, -4)))
        sites = [i for i in range(n - 1) if i == j or i + 1 == j]
        if len(sites) == 1:
            if all_e and j == 0:
                sites.insert(0, n - 1)
            else:
                sites.append(n - 1)
        for i in sites:
            y = -8 * (i + 1)
            if all_e and i == n - 1:
                y = -8 + 5 if j == 0 else -8 * (n - 1) - 5
            d = (1 if i == j else -1) if i < n - 1 else 0
            row.append((outer + d, y + 2, -4))
            if i < n - 1:
                hubs[j, i] = len(row)
            row.extend(((outer, y, -4), (outer + d, y - 2, -4)))
        row.extend(((outer, bottom, -4), (4 * j, bottom, -4)))
        assert len(row) == len(slots) + 12
        paths.append(tuple(row))
    size = len(paths[0])
    bridges = tuple(
        (i * size + hubs[i, i], (i + 1) * size + hubs[i + 1, i]) for i in range(n - 1)
    )
    return tuple(paths), bridges


def molecule(n, capacity, k, *, all_e=False):
    paths, bridges = draw(n, capacity, k, all_e=all_e)
    size = len(paths[0])
    graph = Chem.RWMol()
    for p in paths:
        for _ in p:
            graph.AddAtom(Chem.Atom(6))
    for j in range(n):
        for i in range(size):
            graph.AddBond(size * j + i, size * j + (i + 1) % size, Chem.BondType.SINGLE)
    for a, b in bridges:
        graph.AddBond(a, b, Chem.BondType.DOUBLE)
    methyls = []
    if all_e:
        for center, side in ((bridges[0][0] - 1, 1), (bridges[-1][1] + 1, -1)):
            x, y, z = paths[center // size][center % size]
            for dz in (-17 / 8, 17 / 8):
                v = graph.AddAtom(Chem.Atom(6))
                graph.AddBond(center, v, Chem.BondType.SINGLE)
                methyls.append((v, (x + 1.5 * side, y + 0.25 * side, z + dz)))
    m = graph.GetMol()
    Chem.SanitizeMol(m)
    conf = Chem.Conformer(m.GetNumAtoms())
    conf.Set3D(True)
    for j, path in enumerate(paths):
        for i, pt in enumerate(path):
            conf.SetAtomPosition(j * size + i, pt)
    for v, pt in methyls:
        conf.SetAtomPosition(v, pt)
    m.AddConformer(conf)
    Chem.AssignStereochemistryFrom3D(m)
    m.SetProp(
        "_Name", f"Polygonal Brunnian alkene chain: n={n}, capacity={capacity}, k={k}"
    )
    m.SetProp(
        "ModelScope",
        "Schematic polygonal carbon embedding in arbitrary length units. No energy optimization.",
    )
    return m


def extract(m):
    if m is None or not m.GetNumConformers() or not m.GetConformer().Is3D():
        raise ValueError("expected a 3D molecular graph")
    adj = {}
    for a in m.GetAtoms():
        if (
            a.GetIsotope()
            or a.GetAtomMapNum()
            or a.GetFormalCharge()
            or a.GetNumRadicalElectrons()
        ):
            raise ValueError(
                "expected neutral unlabelled unmapped closed-shell hydrocarbon"
            )
        if (
            a.GetAtomicNum() == 1
            and a.GetDegree() == 1
            and a.GetNeighbors()[0].GetAtomicNum() == 6
        ):
            continue
        if a.GetAtomicNum() != 6 or a.GetTotalValence() != 4:
            raise ValueError("expected tetravalent carbons")
        adj[a.GetIdx()] = []
    bridges = []
    for bond in m.GetBonds():
        a, b = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        if a not in adj or b not in adj:
            continue
        if bond.GetBondType() == Chem.BondType.SINGLE:
            adj[a].append(b)
            adj[b].append(a)
        elif bond.GetBondType() == Chem.BondType.DOUBLE:
            bridges.append((a, b))
        else:
            raise ValueError("unsupported bond order")
    # Permit the optional pair of terminal gem-dimethyl groups, and verify
    # every heavy bond in 3D, including the pendant methyls.
    leaves = {v: ns[0] for v, ns in adj.items() if len(ns) == 1}
    decorated = {}
    hubs = {v for pair in bridges for v in pair}
    for v, c in leaves.items():
        if v in hubs or c in leaves or c in hubs:
            raise ValueError("unexpected pendant carbon")
        decorated[c] = decorated.get(c, 0) + 1
        adj[c].remove(v)
        del adj[v]
    if decorated and sorted(decorated.values()) != [2, 2]:
        raise ValueError("expected two gem-dimethyl groups")
    if any(len(v) != 2 for v in adj.values()):
        raise ValueError("cutting all double bonds must give cycles")
    cycles = []
    unseen = set(adj)
    while unseen:
        h = min(unseen)
        row = [h]
        prev, cur = h, min(adj[h])
        while cur != h:
            row.append(cur)
            a, b = adj[cur]
            prev, cur = cur, a if b == prev else b
        cycles.append(tuple(row))
        unseen.difference_update(row)
    if decorated:
        terminal = [cy for cy in cycles if len(set(cy) & hubs) == 1]
        if len(terminal) != 2:
            raise ValueError("expected two terminal rings")
        for cy in terminal:
            centers = [v for v in cy if v in decorated]
            if len(centers) != 1 or not hubs.intersection(adj[centers[0]]):
                raise ValueError(
                    "expected one adjacent gem-dimethyl group on each terminal ring"
                )
    coords = m.GetConformer().GetPositions()
    if not all(isfinite(float(v)) for row in coords for v in row):
        raise ValueError("nonfinite coordinates")
    xyz = [tuple(round(float(v) * 1_000_000) for v in row) for row in coords]
    embedded(xyz, [*(e for cy in cycles for e in edges(cy)), *bridges, *leaves.items()])
    return xyz, tuple(cycles), tuple(bridges)


def at(row, vertex):
    j = row.index(vertex)
    return row[j:] + row[:j]


def reverse(row):
    return row[:1] + row[:0:-1]


def interior_frames(cycles, bridges, other_end):
    """Recover the path order and its two-hub directions from incidence alone."""
    n = len(cycles)
    if n < 3 or len(bridges) != n - 1:
        raise ValueError("expected a chain on at least three cycles")
    owner = {v: j for j, cy in enumerate(cycles) for v in cy}
    hubs = [{} for _ in cycles]
    for a, b in bridges:
        j, t = owner[a], owner[b]
        if j == t or t in hubs[j] or a in hubs[j].values() or b in hubs[t].values():
            raise ValueError("non-path bridge graph")
        hubs[j][t] = a
        hubs[t][j] = b
    ends = [j for j, ns in enumerate(hubs) if len(ns) == 1]
    if len(ends) != 2 or any(len(ns) not in (1, 2) for ns in hubs):
        raise ValueError("bridge graph must be a path")
    order = [ends[bool(other_end)]]
    while True:
        nex = [v for v in hubs[order[-1]] if v not in order]
        if not nex:
            break
        order.append(nex[0])
    if len(order) != n:
        raise ValueError("disconnected bridge graph")
    rows = [cycles[j] for j in order]
    for i in range(1, n - 1):
        j = order[i]
        cy = at(rows[i], hubs[j][order[i - 1]])
        delta = cy.index(hubs[j][order[i + 1]])
        if 2 * delta == len(cy):
            raise ValueError("interior alkene hubs are antipodal")
        rows[i] = cy if 2 * delta < len(cy) else reverse(cy)
    return rows, order, hubs


def chemical_frames(xyz, cycles, bridges, *, other_end=False):
    """Orient the terminal rings using same-side alkene pairing."""
    rows, order, hubs = interior_frames(cycles, bridges, other_end)
    n = len(rows)
    for i in range(n - 1):
        a, b = order[i : i + 2]
        ra = at(rows[i], hubs[a][b])
        rb = at(rows[i + 1], hubs[b][a])
        matched = same_side(xyz, ra, rb)
        if i == 0:
            rows[0] = ra if matched else reverse(ra)
        if i == n - 2:
            rows[-1] = rb if matched else reverse(rb)
    return tuple(rows)


def reduce_straight(xyz, row):
    """Only remove exact straight subdivisions; cyclic starts may change."""
    path = list(row)
    while True:
        for i, b in enumerate(path):
            u, v = (
                sub(xyz[b], xyz[path[i - 1]]),
                sub(xyz[path[(i + 1) % len(path)]], xyz[b]),
            )
            if not any(cross(u, v)) and dot(u, v) > 0:
                del path[i]
                break
        else:
            return tuple(path)


def read(m, *, other_end=False, views=None):
    xyz, cycles, bridges = extract(m)
    return read_frames(
        xyz, chemical_frames(xyz, cycles, bridges, other_end=other_end), views
    )


def graph_frames(vertex_count, bonds, *, other_end=False):
    """No coordinates, bond orders, isotope labels, alkene stereo or ring lists enter here.

    Each atom is a graph vertex, including every degree-two carbon. This
    vertex-preserving equivalence is stronger than topological equivalence
    after suppressing all degree-two vertices.
    """
    adj = {i: set() for i in range(vertex_count)}
    for a, b in bonds:
        if a not in adj or b not in adj or a == b or b in adj[a]:
            raise ValueError("invalid heavy-atom edge")
        adj[a].add(b)
        adj[b].add(a)
    leaves = {i: next(iter(ns)) for i, ns in adj.items() if len(ns) == 1}
    marks = set(leaves.values())
    if (
        len(leaves) != 4
        or len(marks) != 2
        or any(len(adj[i]) != 4 or len(adj[i] & leaves.keys()) != 2 for i in marks)
    ):
        raise ValueError("two gem-dimethyl landmarks required")
    for leaf, c in leaves.items():
        adj[c].remove(leaf)
        del adj[leaf]
    # In this family each connecting edge joins two trivalent hubs; all
    # ring neighbours of a hub are divalent after terminal methyl removal.
    # The subsequent disjoint-cycle and path checks certify the decomposition.
    bridges = [
        (a, b)
        for a, ns in adj.items()
        for b in ns
        if a < b and len(ns) == len(adj[b]) == 3
    ]
    for a, b in bridges:
        adj[a].remove(b)
        adj[b].remove(a)
    if any(len(ns) != 2 for ns in adj.values()):
        raise ValueError("expected disjoint cycles connected by distinct hubs")
    cycles = []
    unseen = set(adj)
    while unseen:
        h = min(unseen)
        prev = h
        cur = min(adj[h])
        row = [h]
        while cur != h:
            row.append(cur)
            (nxt,) = adj[cur] - {prev}
            prev, cur = cur, nxt
        unseen.difference_update(row)
        cycles.append(tuple(row))
    rows, order, hubs = interior_frames(cycles, bridges, other_end)
    for i, j in ((0, 1), (-1, -2)):
        cy = at(rows[i], hubs[order[i]][order[j]])
        if (
            len(marks.intersection(cy)) != 1
            or len(marks.intersection((cy[1], cy[-1]))) != 1
        ):
            raise ValueError("terminal landmark must neighbour its hub")
        # From the starting end, go away from its gem; at the finishing end,
        # go toward its gem. Thus chain reversal reverses both terminal walks.
        rows[i] = cy if (cy[1] in marks) == (i == -1) else reverse(cy)
    return tuple(rows)


def bare_read(xyz, bonds, *, other_end=False, views=None):
    """Read the signed link using spatial coordinates and unweighted edges only.

    xyz must give integer Cartesian grid points. No alkene matching is needed.
    """
    if any(len(pt) != 3 or any(type(v) is not int for v in pt) for pt in xyz):
        raise ValueError("expected integer Cartesian coordinates")
    bonds = tuple(bonds)
    frames = graph_frames(len(xyz), bonds, other_end=other_end)
    embedded(xyz, bonds)
    return read_frames(xyz, frames, views)


def read_frames(xyz, frames, views):
    rows = tuple(reduce_straight(xyz, r) for r in frames)
    if views is None:
        views = (
            (a, b, 10**7) for a, b in ((1, 3), (3, 2), (7, 11), (13, 17), (19, 31))
        )
    for view in views:
        try:
            words = exact_diagram(xyz, rows, view)
        except Irregular:
            continue
        return diagram_milnor(words, tuple(range(1, len(rows) + 1)))
    raise ValueError("no regular projection in requested finite search")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rings", type=int)
    parser.add_argument("capacity", type=int)
    parser.add_argument("power", type=int)
    parser.add_argument("sdf", type=Path)
    parser.add_argument(
        "--all-e",
        action="store_true",
        help="add two terminal gem-dimethyl groups, making every C=C E",
    )
    args = parser.parse_args()
    mol = molecule(args.rings, args.capacity, args.power, all_e=args.all_e)
    with Chem.SDWriter(str(args.sdf)) as writer:
        writer.write(mol)
    print(
        f"Polygonal carbon atoms: {mol.GetNumAtoms()}; chemical Milnor coefficient: {read(mol)}"
    )
