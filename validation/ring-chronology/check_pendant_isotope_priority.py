"""Check terminal isotope compression against the full retained staged tree."""
from itertools import combinations
from pathlib import Path
import sys

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_rule1a_reporter import ReporterLimit
from check_cage_isotope_activation import cage, prism
from fresh_isotope_priority import compare_carriers, true_weight
from isotope_priority_key import first_difference, priority_keys
from pendant_isotope_priority import PendantPriority


def expanded(mol, path, zero):
    # Unfold physical simple paths including every explicit terminal. Locate
    # the exact original occurrence before directing edges from the new focus.
    m = Chem.AddHs(mol)
    paths = [path[:1]]
    edges = [[]]
    labels = []
    for i, p in enumerate(paths):
        atom = m.GetAtomWithIdx(p[-1])
        z = atom.GetAtomicNum()
        duplicate = p[-1] in p[:-1]
        origin = (True, -p.index(p[-1])) if duplicate else (False, 0)
        mass = (0 if zero else true_weight(z, 0)) if duplicate else true_weight(z, atom.GetIsotope())
        labels.append((z, origin, mass))
        if duplicate:
            continue
        for nbr in atom.GetNeighbors():
            w = nbr.GetIdx()
            if len(p) > 1 and w == p[-2]:
                continue
            edges[i].append(len(paths))
            edges.append([i])
            paths.append((*p, w))
    q = paths.index(path)
    keys = priority_keys([(q, w) for w in edges[q]],
                         lambda edge: ((edge[1], u) for u in edges[edge[1]] if u != edge[0]),
                         lambda edge: labels[edge[1]])
    return {paths[w][-1]: key for w, key in zip(edges[q], keys)}, len(paths)


def check(m, paths):
    for zero in (False, True):
        compact = PendantPriority(m, paths[0][0], zero_duplicate_mass=zero)
        for path in paths:
            small = compact.carrier_keys(path)
            full, count = expanded(m, path, zero)
            assert len(compact.tree) < count
            assert small.keys() == full.keys()
            for a, b in combinations(full, 2):
                sign, stage = first_difference(small[a], small[b])
                assert (sign, stage) == first_difference(full[a], full[b]), (path, a, b)
                if len(path) == 1:
                    direct = compare_carriers(m, path[0], (a, b), zero_duplicate_mass=zero)
                    assert (sign, stage) == (direct.sign, {None: None, "1a": 0, "1b": 1,
                                                           "2": 2}[direct.rule])


def test_mass_reversal():
    # Carrier 1 has D, carrier 4 has H, and only carrier 4 sees 13C as an
    # immediate child. In their shared mass row, that carbon precedes H/D.
    # Moving H masses onto the carrier label would give the opposite answer.
    for m in (Chem.AddHs(Chem.MolFromSmiles("C1CCCC1")), cage(*prism(5))[1]):
        d = next(a for a in m.GetAtomWithIdx(1).GetNeighbors() if a.GetAtomicNum() == 1)
        d.SetIsotope(2)
        m.GetAtomWithIdx(3).SetIsotope(13)
        r = compare_carriers(m, 0, (1, 4))
        assert (r.sign, r.rule, r.phase, r.first.sphere) == (-1, "2", "shallow sort", 2)
        keys = PendantPriority(m, 0).carrier_keys((0,))
        assert first_difference(keys[1], keys[4]) == (-1, 2)
        def concatenated(v):
            a = m.GetAtomWithIdx(v)
            return a.GetIsotope(), sorted((n.GetIsotope() for n in a.GetNeighbors()
                                           if n.GetAtomicNum() == 1), reverse=True)
        assert concatenated(1) > concatenated(4)
        check(m, [(0,), (0, 1), (0, 4, 3)])


def test_ternary_transfer_reversal():
    # Positive rail: continuing carbon 2 is natural; its sibling 6 is 14C.
    # Negative rail: continuation 3 and sibling 9 are both 13C. The C labels
    # give sorted rows [14, natural] > [13,13]. After transfer each H label
    # is read at the next sphere, with the continuation before its sibling.
    for transferred, want, sphere in ((False, 1, 2), (True, -1, 3)):
        m = cage(*prism(5))[1]
        for v, tier in ((6, 2), (3, 1), (9, 1)):
            atom = m.GetAtomWithIdx(v)
            if transferred:
                atom, = [n for n in atom.GetNeighbors() if n.GetAtomicNum() == 1]
            atom.SetIsotope(tier + (1 if transferred else 12))
        keys = PendantPriority(m, 0).carrier_keys((0,))
        assert first_difference(keys[1], keys[4]) == (want, 2)
        result = compare_carriers(m, 0, (1, 4))
        assert (result.sign, result.rule, result.first.sphere) == (want, "2", sphere)


def test_spiro_origin():
    # The older return at original depth one outranks a return to the
    # spiro carbon at depth four. The entry-side 18O favours the other arm.
    m = Chem.MolFromSmiles("CC1COC2(C[18O]2)OC1")
    path = (0, 1, 2, 3, 4)
    check(m, [(0,), path])
    keys = PendantPriority(m, 0).carrier_keys(path)
    assert first_difference(keys[7], keys[6]) == (1, 1)
    assert keys[7][2][0] < keys[6][2][0]


def test_mixed_ports():
    for smiles, paths in [
        ("N1C(F)(Cl)C([35Cl])([37Cl])OCC1", [(0,), (0, 1), (0, 1, 4)]),
        ("[2H]C1([3H])COC1", [(1,), (1, 3), (1, 3, 4)]),
        ("C1C(Br)(I)C(F)(Cl)C1", [(0,), (0, 1), (0, 1, 4)]),
        ("CC(C)(C)C", [(0,), (0, 1)]),
    ]:
        check(Chem.MolFromSmiles(smiles), paths)
    m = Chem.MolFromSmiles("C")
    tree = PendantPriority(m, 0, max_nodes=1)
    assert len(tree.carrier_keys((0,), max_rows=1)) == 4
    try:
        PendantPriority(Chem.MolFromSmiles("C1CC1"), 0, max_nodes=1)
    except ReporterLimit:
        pass
    else:
        raise AssertionError("Backbone limit should fire on a carbon ring")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    test_mass_reversal()
    test_ternary_transfer_reversal()
    test_spiro_origin()
    test_mixed_ports()
    print("Explicit and pendant-compressed staged priorities agree at all tested ports.")
    print("Cyclopentane and pentagonal prismane both reverse the parent-label shortcut.")
