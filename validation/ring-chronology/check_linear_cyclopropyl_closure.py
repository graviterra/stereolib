"""Check Fable's linear alkane series with a terminal cyclopropyl change."""

from itertools import product

from check_carbon_ring_closure import complement, labels, set_hands
from rdkit import Chem
from rdkit.Chem import rdMolDescriptors


def check(k, s):
    m = Chem.RWMol()

    def carbon(parent=None):
        i = m.AddAtom(Chem.Atom(6))
        if parent is not None:
            m.AddBond(parent, i, Chem.BondType.SINGLE)
        return i

    p = carbon()
    units = []
    for _ in range(2 * k):
        p = carbon(p)
        units.append(p)
        carbon(p)
        for _ in range(s):
            p = carbon(p)
    cap = carbon(p)
    end = carbon(carbon(cap))
    old = m.GetMol()
    m.AddBond(cap, end, Chem.BondType.SINGLE)
    ring = m.GetMol()
    n = 2 * k * (s + 2) + 4
    for graph, h in ((old, 2 * n + 2), (ring, 2 * n)):
        Chem.SanitizeMol(graph)
        assert rdMolDescriptors.CalcMolFormula(graph) == f"C{n}H{h}"
        assert {
            i
            for i, _ in Chem.FindMolChiralCenters(
                graph, includeUnassigned=True, useLegacyImplementation=False
            )
        } == set(units[1:])
        assert all(not graph.GetAtomWithIdx(i).IsInRing() for i in units)
    sites = units[1:]
    patterns = (
        product((0, 1), repeat=len(sites)) if k <= 3 else [tuple(i % 2 for i in sites)]
    )
    count = 0
    for bits in patterns:
        for graph in (old, ring):
            set_hands(graph, sites, bits)
        a, b = labels(old, sites), labels(ring, sites)
        assert b == a[: k - 1] + complement(a[k - 1 :])
        count += 1
    return count


if __name__ == "__main__":
    cases = [(k, s) for k in range(1, 13) for s in (1, 2, 5)] + [(16, 1), (5, 30)]
    total = sum(check(k, s) for k, s in cases)
    print(
        f"{len(cases)} graph pairs, {total} hand patterns: the last k centres switch, the first k-1 retain their letters."
    )
