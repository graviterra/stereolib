"""Check the dense odd family, including its old stereocentre outside the new ring."""

from itertools import product

from check_carbon_ring_closure import complement, labels, ligand_keys, set_hands
from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors


def skeleton(k, closed):
    if k < 3 or k % 2 != 1:
        raise ValueError("expected an odd number of centres, at least three")
    n = k + 1
    mol = Chem.RWMol()

    def carbon(parent=None):
        atom = mol.AddAtom(Chem.Atom(6))
        if parent is not None:
            mol.AddBond(parent, atom, Chem.BondType.SINGLE)
        return atom

    for i in range(n):
        carbon(i - 1 if i else None)
    p = carbon(0)
    carbon(p)
    iso = carbon(p)
    carbon(iso)
    carbon(iso)
    for i in range(1, n - 1):
        carbon(i)
    carbon(carbon(n - 1))
    if closed:
        mol.AddBond(0, n - 1, Chem.BondType.SINGLE)
    result = mol.GetMol()
    Chem.SanitizeMol(result)
    return result


def check(k):
    n = k + 1
    opened, ring = (skeleton(k, closed) for closed in (False, True))
    sites = [*range(1, n - 1), n]
    carbons = 2 * k + 7
    for mol, h in [(opened, 2 * carbons + 2), (ring, 2 * carbons)]:
        assert rdMolDescriptors.CalcMolFormula(mol) == f"C{carbons}H{h}"
    assert {
        i
        for i, _ in Chem.FindMolChiralCenters(
            opened, includeUnassigned=True, useLegacyImplementation=False
        )
    } == set(sites)

    def neighbours(mol, i):
        return [v.GetIdx() for v in mol.GetAtomWithIdx(i).GetNeighbors()]

    for i in sites:
        assert neighbours(opened, i) == neighbours(ring, i)
    if k <= 11:
        for i in sites[:-1]:
            keys = ligand_keys(ring, i)
            near, far = (i - 1, i + 1) if i < n // 2 else (i + 1, i - 1)
            a, b = keys[near], keys[far]
            assert a > b
            assert (
                next(j for j, pair in enumerate(zip(a, b), 1) if pair[0] != pair[1])
                == min(i, n - 1 - i) + 2
            )
    patterns = product((0, 1), repeat=k) if k <= 9 else [(0,) * k]
    seen = set()
    for bits in patterns:
        for mol in (opened, ring):
            set_hands(mol, sites, bits)
        old = labels(opened, sites)
        assert labels(ring, sites) == complement(old)
        seen.add(old)
    assert len(seen) == (2**k if k <= 9 else 1)


def check_three_site_minimum():
    """Read the separate 12-carbon census witness with RDKit for every old hand."""
    m = Chem.RWMol()
    for _ in range(12):
        m.AddAtom(Chem.Atom(6))
    for u, v in (
        (0, 1),
        (0, 4),
        (0, 5),
        (1, 6),
        (1, 11),
        (2, 3),
        (2, 7),
        (2, 11),
        (3, 8),
        (3, 9),
        (8, 10),
    ):
        m.AddBond(u, v, Chem.BondType.SINGLE)
    opened = m.GetMol()
    m.AddBond(9, 11, Chem.BondType.SINGLE)
    closed = m.GetMol()
    for graph in (opened, closed):
        Chem.SanitizeMol(graph)
    sites = (1, 2, 3)
    assert {
        i
        for i, _ in Chem.FindMolChiralCenters(
            opened, includeUnassigned=True, useLegacyImplementation=False
        )
    } == set(sites)
    for bits in product((0, 1), repeat=3):
        for graph in (opened, closed):
            set_hands(graph, sites, bits)
        assert labels(closed, sites) == complement(labels(opened, sites))


if __name__ == "__main__":
    check_three_site_minimum()
    counts = (*range(3, 34, 2), 63, 127)
    for count in counts:
        check(count)
    print(
        f"RDKit {rdBase.rdkitVersion} verified {len(counts)} odd counts through 127 "
        "and all 680 indexed hand patterns for k = 3, 5, 7, 9."
    )
