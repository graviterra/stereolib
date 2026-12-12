"""Independently locate the decisive atomic-number sphere at both ends of each ring C=C."""

import sys
from collections import Counter
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

from check_conjugated_alkene_orbit import arm_rows

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import retained_tree
from polycyclic_alkene_priority import _graph
from ring_return_witness import build


def charge_tree(atoms, edges, z, prev, current, depth, replace=None):
    """Unordered rooted nuclear-charge tree with an optional methyl substitution."""
    label = z[atoms[current]]
    if depth == 1:
        return label, ()
    if current == replace:
        return label, ((1, ()),) * 3
    return label, tuple(sorted(charge_tree(atoms, edges, z, current, j, depth - 1, replace)
                               for j in edges[current] if j != prev))


def compare_end(z, adj, extra, n, ring_order, marked):
    p, *_, q = ring_order  # around the long way to the alkene partner
    ring = ring_order[1]
    outside, = set(adj[p]) - {q, ring}
    assert (z[outside], z[ring]) == (6 if marked else 1, 6)
    total_nodes = 0
    for entered in (False, True):
        root = q if entered else p
        atoms, tree, real, *_ = retained_tree(root, z, adj, extra, [0] * len(z), {},
                                               10 * len(z), ValueError)
        total_nodes += len(atoms)
        focus = next(i for i in tree[0] if real[i] and atoms[i] == p) if entered else 0
        starts = [next(i for i in tree[focus] if real[i] and atoms[i] == site) for site in (ring, outside)]
        rows = [arm_rows(atoms, tree, real, z, focus, i, n) for i in starts]
        first = next(i for i, (a, b) in enumerate(zip(*rows), 1) if a != b)
        assert first == (n if marked else 1)
        assert (rows[0] > rows[1]) == (not marked or not entered)
        if not marked:
            continue
        parent, current = focus, starts[0]
        for site in ring_order[2:]:
            # Traversing a double bond also emits a terminal carbon copy at
            # the same labelled atom. Follow the real one except at closure.
            candidates = [i for i in tree[current] if i != parent and atoms[i] == site
                          and real[i] == (not entered or site != q)]
            assert len(candidates) == 1
            parent, current = current, candidates[0]
        # The returned partner has two copies of p and either H or its own
        # pendant. Entering the focus from q makes q itself a return copy.
        block = sorted(z[atoms[i]] for i in tree[current] if i != parent)
        q_outside, = set(adj[q]) - {p, ring_order[-2]}
        assert block == ([] if entered else sorted((6, 6, z[q_outside])))
        identities = sorted((atoms[i], bool(real[i])) for i in tree[current] if i != parent)
        assert identities == ([] if entered else sorted(((p, False), (p, False), (q_outside, True))))
        repaired = charge_tree(atoms, tree, z, focus, starts[0], n, replace=current)
        pendant = charge_tree(atoms, tree, z, focus, starts[1], n)
        assert repaired == pendant
    return total_nodes


def graph_axes(mol, spacers):
    n = sum(spacers) + 2 * len(spacers)
    cycle, = mol.GetRingInfo().AtomRings()
    assert set(cycle) == set(range(n)) and mol.GetNumAtoms() == mol.GetNumBonds()
    expected = []
    p = 0
    for gap in spacers:
        expected.append((p, p + 1))
        p += gap + 2
    actual = {tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in mol.GetBonds()
              if b.IsInRing() and b.GetBondType() == Chem.BondType.DOUBLE}
    assert actual == set(expected)
    return n, expected


def stock(spacers, marks, axes):
    pairings = ("C" * len(axes), "".join("CT"[i % 2] for i in range(len(axes))))
    count = 0
    for pairing, mask in product(sorted(set(pairings)), product("01", repeat=len(axes))):
        mol, _ = build(spacers, marks, pairing=pairing, reverse=mask)
        rdCIPLabeler.AssignCIPLabels(mol)
        for (p, q), rev, ch, mark in zip(axes, mask, pairing, marks, strict=True):
            bond = mol.GetBondBetweenAtoms(p, q)
            entered_marked = mark in (("L", "B") if rev == "1" else ("R", "B"))
            assert bond.GetProp("_CIPCode") == ("E" if (ch == "T") ^ entered_marked else "Z")
        count += 1
    return count


def check(spacers, marks):
    mol, _ = build(spacers, marks)
    n, axes = graph_axes(mol, spacers)
    _, z, adj, extra = _graph(mol)
    decisions = Counter()
    nodes = 0
    for (p, q), mark in zip(axes, marks, strict=True):
        for focus, step, marked in ((p, -1, mark in "LB"), (q, 1, mark in "RB")):
            path = [(focus + step * i) % n for i in range(n)]
            nodes += compare_end(z, adj, extra, n, path, marked)
            decisions[n if marked else 1] += 2
    count = stock(spacers, marks, axes) if n >= 8 else 0
    print(f"spacers {spacers}, marks {marks}, C{mol.GetNumAtoms()}, "
          f"decisions by sphere {dict(decisions)}, {nodes} occurrence nodes, "
          f"{count} configured stock records")
    return sum(decisions.values()), nodes, count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    print(f"RDKit {rdBase.rdkitVersion}")
    cases = (((1,), "B"), ((1, 1), "BB"), ((2, 2), "LL"), ((1, 2, 0), "BBB"),
             ((1, 0, 2, 1), "0LRB"), ((2, 4, 0), "R0L"), ((4, 1, 2), "000"),
             ((1, 0, 1, 0), "BBBB"))
    totals = tuple(map(sum, zip(*(check(spacers, marks) for spacers, marks in cases))))
    print(f"{totals[0]} fresh/entered end decisions; {totals[1]} occurrence nodes; {totals[2]} stock records.")
