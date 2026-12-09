"""Canonical research identifier for connected, decorated unicyclic PL graphs.

Atom/bond colours are strings. Each relational fact consists of a named relation
and an ordered tuple of atom indices. Vertex order within the input has no meaning.
The public JSON code uses canonical adjacency itself, never a hash in its place.
"""

import argparse
from collections import deque
from itertools import count, product
import json
from operator import index
from pathlib import Path

import pynauty
import regina
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler
from alkene_ring_linking import embedded
from ring_link_diagram import Irregular, exact_diagram
from oriented_knot_name import knot_name, Inconclusive


def constitution(vertex, bonds):
    n = len(vertex)
    adj = [set() for _ in vertex]
    for i, j, _ in bonds:
        if not (0 <= i < n and 0 <= j < n and i != j) or j in adj[i]:
            raise ValueError("expected a simple atom graph")
        adj[i].add(j)
        adj[j].add(i)
    if n < 3 or len(bonds) != n:
        raise ValueError("expected exactly one cycle")
    reached = {0}
    stack = [0]
    while stack:
        a = stack.pop()
        new = adj[a] - reached
        reached.update(new)
        stack.extend(new)
    if len(reached) != n:
        raise ValueError("disconnected graph")
    core = [a.copy() for a in adj]
    leaves = deque(i for i, a in enumerate(core) if len(a) == 1)
    while leaves:
        u = leaves.pop()
        v = core[u].pop()
        core[v].remove(u)
        if len(core[v]) == 1:
            leaves.append(v)
    start = next(i for i, a in enumerate(core) if a)
    row = [start]
    prev = start
    v = min(core[start])
    while v != start:
        row.append(v)
        prev, v = v, (core[v] - {prev}).pop()
    return row


def diagram(xyz, ring, view=None):
    if view is None:

        def directions():
            yield (0, 0, 1)
            # All nonzero lattice directions, layer by layer; a regular one
            # exists for any embedded polygon (straight-through vertices allowed).
            for k in count(1):
                for v in product(range(-k, k + 1), repeat=3):
                    if max(map(abs, v)) == k:
                        yield v

        views = directions()
    else:
        views = (view,)
    for v in views:
        try:
            (row,) = exact_diagram(xyz, [ring], v)
        except Irregular:
            continue
        return row
    raise Irregular("supplied projection is not regular")


def from_events(row):
    signs = {a: s for a, o, s in row}
    ids = {a: i for i, a in enumerate(signs)}
    data = [1, len(row)]
    for a, o, _ in row:
        data.extend([ids[a], 1 if o else -1])
    for a, s in signs.items():
        data.extend([ids[a], s])
    return regina.Link.fromJenkins(data)


def chemically_rooted(vertex, bonds, relations, first, second):
    """Canonical ordered adjacency of a colour-partitioned incidence graph."""
    colors = []
    adj = []

    def node(color):
        colors.append(color)
        adj.append(set())
        return len(colors) - 1

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    for i, v in enumerate(vertex):
        node(("atom", v, 1 if i == first else 2 if i == second else 0))
    for i, j, b in bonds:
        q = node(("bond", b))
        join(q, i)
        join(q, j)
    for label, args in set((r, tuple(t)) for r, t in relations):
        q = node(("fact", label, len(args)))
        for pos, i in enumerate(args):
            if not 0 <= i < len(vertex):
                raise ValueError("invalid atom in relation")
            k = node(("slot", pos))
            join(k, q)
            join(k, i)
    classes = {}
    for i, c in enumerate(colors):
        classes.setdefault(c, set()).add(i)
    g = pynauty.Graph(
        len(colors),
        adjacency_dict=dict(enumerate(adj)),
        vertex_coloring=[classes[c] for c in sorted(classes)],
    )
    order = pynauty.canon_label(g)
    number = {v: i for i, v in enumerate(order)}
    return tuple((colors[v], tuple(sorted(number[w] for w in adj[v]))) for v in order)


def name(record, *, max_states=2000, max_candidates=5000):
    vertex = list(record["vertex"])
    bonds = list(record["bonds"])
    rel = list(record.get("relations", []))
    xyz = [tuple(map(index, row)) for row in record["xyz"]]
    if len(xyz) != len(vertex) or any(len(p) != 3 for p in xyz):
        raise ValueError("atom/coordinate mismatch")
    ring = constitution(vertex, bonds)
    embedded(xyz, [(i, j) for i, j, b in bonds])
    best = None
    directions = set()
    for pos, i in enumerate(ring):
        for d in (1, -1):
            key = chemically_rooted(vertex, bonds, rel, i, ring[(pos + d) % len(ring)])
            if best is None or key < best:
                best = key
                directions = {d}
            elif key == best:
                directions.add(d)
    k = from_events(diagram(xyz, ring))
    names = []
    for d in sorted(directions):
        v = regina.Link(k)
        if d < 0:
            v.reverse()
        names.append(knot_name(v, max_states=max_states, max_candidates=max_candidates))
    return {
        "schema": "unicyclic-pl-1",
        "rooted_incidence": best,
        "oriented_knot": min(names),
    }


def sdf_record(m, *, scale=10**6):
    """SDF adapter with ordinary resolved tetrahedral and E/Z labels as colours.

    Keep explicit-H representation as supplied. More general stereo relations
    can be passed directly to name(). Unspecified stereo is a separate state.
    """
    if m is None or m.GetNumConformers() != 1 or not m.GetConformer().Is3D():
        raise ValueError("expected one 3D conformer")
    m = Chem.Mol(m)
    if any(a.HasQuery() for a in m.GetAtoms()) or any(
        b.HasQuery() for b in m.GetBonds()
    ):
        raise ValueError("query atoms and bonds need explicit relations")
    for item in (*m.GetAtoms(), *m.GetBonds()):
        if item.HasProp("_CIPCode"):
            item.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    v = []
    b = []
    for a in m.GetAtoms():
        if a.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED and not a.HasProp(
            "_CIPCode"
        ):
            raise ValueError("explicit atom stereo is unsupported by this SDF adapter")
        v.append(
            json.dumps(
                [
                    a.GetAtomicNum(),
                    a.GetIsotope(),
                    a.GetFormalCharge(),
                    a.GetNumRadicalElectrons(),
                    a.GetTotalNumHs(),
                    a.GetProp("_CIPCode") if a.HasProp("_CIPCode") else "",
                ]
            )
        )
    directed = []
    for e in m.GetBonds():
        if e.GetBondType() == Chem.BondType.DATIVE:
            directed.append(
                ("dative donor to acceptor", [e.GetBeginAtomIdx(), e.GetEndAtomIdx()])
            )
        elif e.GetBondType() not in (
            Chem.BondType.SINGLE,
            Chem.BondType.DOUBLE,
            Chem.BondType.TRIPLE,
            Chem.BondType.AROMATIC,
        ):
            raise ValueError("this bond type requires an explicit chemical relation")
        if e.GetStereo() != Chem.BondStereo.STEREONONE and not e.HasProp("_CIPCode"):
            raise ValueError("explicit bond stereo is unsupported by this SDF adapter")
        b.append(
            (
                e.GetBeginAtomIdx(),
                e.GetEndAtomIdx(),
                str(e.GetBondType())
                + "/"
                + (e.GetProp("_CIPCode") if e.HasProp("_CIPCode") else ""),
            )
        )
    if len(m.GetStereoGroups()):
        raise ValueError("enhanced stereo groups need explicit relations")
    return dict(
        vertex=v,
        bonds=b,
        relations=directed,
        xyz=[
            tuple(round(float(x) * scale) for x in p)
            for p in m.GetConformer().GetPositions()
        ],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument(
        "--unbounded",
        action="store_true",
        help="remove search limits; can require impractical resources",
    )
    args = parser.parse_args()
    rec = (
        json.loads(args.input.read_text())
        if args.input.suffix == ".json"
        else sdf_record(Chem.SDMolSupplier(str(args.input), removeHs=False)[0])
    )
    try:
        print(
            json.dumps(
                name(
                    rec,
                    **(
                        {"max_states": None, "max_candidates": None}
                        if args.unbounded
                        else {}
                    ),
                ),
                separators=(",", ":"),
            )
        )
    except Inconclusive as exc:
        parser.exit(2, "Inconclusive: " + str(exc) + "\n")
