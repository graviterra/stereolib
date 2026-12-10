"""Replay remote descriptor reversals caused by closing one terminal propyl group."""

from itertools import product, zip_longest
from random import Random

from check_carbon_ring_closure import complement, labels, set_hands
from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors


def skeleton(k, s):
    """Return the alkane, its cyclopropane, the exceptional ancestry, and the new bond."""
    if k < 1 or s < 0:
        raise ValueError("expected positive height and nonnegative spacer length")
    mol = Chem.RWMol()

    def carbon(parent=None):
        atom = mol.AddAtom(Chem.Atom(6))
        if parent is not None:
            mol.AddBond(parent, atom, Chem.BondType.SINGLE)
        return atom

    top = carbon()
    for _ in range(3):
        carbon(top)
    sites, endpoints = [], []

    def branch(parent, depth, exceptional):
        if depth == k:
            for _ in range(s):
                parent = carbon(parent)
            cap = carbon(parent)
            child = carbon(cap)
            if exceptional:
                endpoints.extend((cap, carbon(child)))
            else:
                carbon(cap)
            return
        focus = carbon(parent)
        if exceptional:
            sites.append(focus)
        branch(focus, depth + 1, exceptional)
        branch(focus, depth + 1, False)

    branch(top, 0, True)
    old = mol.GetMol()
    mol.AddBond(*endpoints, Chem.BondType.SINGLE)
    ring = mol.GetMol()
    for structure in (old, ring):
        Chem.SanitizeMol(structure)
    return old, ring, sites, endpoints


def constitutional_orders(mol, sites):
    """Compare explicit-H path digraphs by Rule 1a on small replay cases."""
    graph = Chem.AddHs(mol)

    def arm(i, path):
        atom = graph.GetAtomWithIdx(i)
        if i in path:
            return ((atom.GetAtomicNum(),), (0, 0, 0))
        next_path = (*path, i)
        children = sorted(
            (
                arm(a.GetIdx(), next_path)
                for a in atom.GetNeighbors()
                if a.GetIdx() != path[-1]
            ),
            reverse=True,
        )
        return ((atom.GetAtomicNum(),),) + tuple(
            tuple(v for row in rows for v in row)
            for rows in zip_longest(*children, fillvalue=())
        )

    for i in sites:
        neighbours = [v.GetIdx() for v in graph.GetAtomWithIdx(i).GetNeighbors()]
        keys = {j: arm(j, (i,)) for j in neighbours}
        assert len(set(keys.values())) == 4
        # Return positions, since AddHs may number hydrogens differently after closure.
        yield tuple(sorted(range(4), key=lambda n: keys[neighbours[n]], reverse=True))


def check(k, s, exhaustive):
    old, ring, sites, ends = skeleton(k, s)
    carbons = 3 + (4 + s) * 2**k
    for mol, hydrogens in [(old, 2 * carbons + 2), (ring, 2 * carbons)]:
        assert rdMolDescriptors.CalcMolFormula(mol) == f"C{carbons}H{hydrogens}"
        reported = Chem.FindMolChiralCenters(
            mol, includeUnassigned=True, useLegacyImplementation=False
        )
        assert {i for i, _ in reported} == set(sites), (k, s, reported)
        for depth, i in enumerate(sites):
            assert not mol.GetAtomWithIdx(i).IsInRing()
            distance = min(len(Chem.GetShortestPath(mol, i, j)) - 1 for j in ends)
            assert distance == s + k - depth
    assert [len(cycle) for cycle in ring.GetRingInfo().AtomRings()] == [3]
    for i in sites:
        assert [a.GetIdx() for a in old.GetAtomWithIdx(i).GetNeighbors()] == [
            a.GetIdx() for a in ring.GetAtomWithIdx(i).GetNeighbors()
        ]
    if k <= 4 and s <= 4:
        for before, after in zip(
            constitutional_orders(old, sites),
            constitutional_orders(ring, sites),
            strict=True,
        ):
            assert before == (0, 2, 1, 3) and after == (0, 1, 2, 3)
    order = list(range(carbons))
    Random(1789 + 31 * k + s).shuffle(order)
    index = {old_id: new_id for new_id, old_id in enumerate(order)}
    moved_sites = [index[i] for i in sites]
    patterns = (
        product((0, 1), repeat=k) if exhaustive else [tuple(j % 2 for j in range(k))]
    )
    words = set()
    for bits in patterns:
        for mol in (old, ring):
            set_hands(mol, sites, bits)
        before = labels(old, sites)
        after = labels(ring, sites)
        assert after == complement(before)
        if not words:
            for mol, expected in ((old, before), (ring, after)):
                assert labels(Chem.RenumberAtoms(mol, order), moved_sites) == expected
        words.add(before)
    assert len(words) == (2**k if exhaustive else 1)
    return len(words)


if __name__ == "__main__":
    cases = [(k, s, True) for k in range(1, 7) for s in (0, 1, 4)]
    cases += [(7, 2, False), (8, 0, False), (3, 32, False), (1, 128, False)]
    total = sum(check(*case) for case in cases)
    print(
        f"RDKit {rdBase.rdkitVersion} verified {len(cases)} structure pairs, "
        f"{total} indexed hand patterns, heights through 8 and spacers through 128."
    )
