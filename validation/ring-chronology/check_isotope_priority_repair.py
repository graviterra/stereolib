"""Check the proposed effective-element mass on the neutral imine fixtures.

In each of the ten isotope profiles, the two real ring carbons and the imine
bond duplicate all have constitutional rank six. Using natural carbon for the
duplicate gives three scalar masses. Descending lexicographic comparison then
defines a total preorder on these profiles. The molecular checks below test
that prediction and the physical tetrahedral hand on three configured series.
They do not establish an ordering theorem for arbitrary molecular digraphs.
"""
from itertools import combinations, product
from pathlib import Path
import sys
from unittest.mock import patch

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_rule1a_reporter import from_smiles
from check_cyclic_isotope_priority import PROFILES, RING_MIDDLE, molecule
from check_isotope_serializations import rows, series
from fresh_isotope_priority import Order, audit_carriers, compare_carriers


def profile_key(profile):
    # Six-decimal weights in millionths. The release falls back to 14 for 14C.
    carbon_masses = {0: 12_010_736, 12: 12_000_000, 13: 13_003_355, 14: 14_000_000}
    return sorted((carbon_masses[i] for i in (*profile, 0)), reverse=True)


def check_profiles():
    for size in RING_MIDDLE:
        stock = {}
        for a, b in product(PROFILES, repeat=2):
            mol, focus, ports, _ = molecule(size, (a, b, (0, 0)))
            stock[a, b] = compare_carriers(mol, focus, ports[:2]).sign
            reading = compare_carriers(mol, focus, ports[:2], effective_mass=True)
            left, right = profile_key(a), profile_key(b)
            want = (left > right) - (left < right)
            assert (reading.sign, reading.rule) == (want, "2" if want else None), (size, a, b, reading)
        assert len(stock) == 100

        triangles = [(a, b, c) for a, b, c in combinations(PROFILES, 3)
                     if stock[a, b] != 0 and stock[a, b] == stock[b, c] == stock[c, a]]
        assert len(triangles) == 19
        for triangle in triangles:
            mol, focus, ports, _ = molecule(size, triangle)
            original = audit_carriers(mol, focus, ports)
            assert original.failure == "strict cycle", (size, triangle, original)
            result = audit_carriers(mol, focus, ports, effective_mass=True)
            ordered = sorted(zip(triangle, ports, strict=True), key=lambda entry: profile_key(entry[0]),
                             reverse=True)
            assert result.classes == tuple((port,) for _, port in ordered), (size, triangle, result)
        print(f"{size}-member ring: 100 ordered profile pairs and all 19 stock cycles checked")


def check_serializations():
    checked = {}
    for label, names, arms, fourth, spectator, _, _ in series():
        if label not in {"four-pyridyl-C13", "four-pyridyl-C14", "four-pyridyl-C15"}:
            continue
        spellings = set()
        for _, order, smiles, _, _ in rows(label, names, arms, fourth, spectator):
            mol = from_smiles(smiles)
            root = mol.GetAtomWithIdx(0)
            ports = tuple(a.GetIdx() for a in root.GetNeighbors())
            audit = audit_carriers(mol, 0, ports, effective_mass=True)
            expected_classes = tuple((ports[order.index(name)],) for name in "CDAB")
            assert audit.classes == expected_classes, (label, order, audit)
            if label == "four-pyridyl-C15":
                assert audit_carriers(mol, 0, ports).classes == expected_classes
            # RDKit's tetrahedral tag is relative to the stored neighbor order.
            # Apply the parity of the permutation to decreasing measured priority.
            # No CIP descriptor enters this calculation.
            indices = [ports.index(port) for (port,) in audit.classes]
            odd = sum(i > j for i, j in combinations(indices, 2)) % 2
            tag = root.GetChiralTag()
            assert tag in (Chem.ChiralType.CHI_TETRAHEDRAL_CCW, Chem.ChiralType.CHI_TETRAHEDRAL_CW)
            clockwise = tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW
            assert not (clockwise ^ bool(odd)), (label, order, tag, indices, "expected S")
            spellings.add(order)
        checked[label] = len(spellings)
        print(f"{label}: {len(spellings)} spellings with C > D > A > B and tetrahedral hand S")
    assert checked == {f"four-pyridyl-C{mass}": 24 for mass in (13, 14, 15)}


def check_audit():
    ports = tuple(range(4))
    pairs = tuple(combinations(ports, 2))
    signs = [[0] * len(ports) for _ in ports]

    def read_pair(_mol, _focus, pair):
        i, j = pair
        return Order(signs[i][j], None, None, None, None)

    with patch("fresh_isotope_priority.compare_carriers", read_pair):
        signs[0][1] = 1
        assert audit_carriers(None, None, ports).failure == "asymmetry"
        preorders = 0
        for values in product((-1, 0, 1), repeat=len(pairs)):
            for (i, j), value in zip(pairs, values, strict=True):
                signs[i][j], signs[j][i] = value, -value
            # Independent definition of transitivity of the weak relation.
            transitive = all(signs[i][j] < 0 or signs[j][k] < 0 or signs[i][k] >= 0
                             for i, j, k in product(ports, repeat=3))
            audit = audit_carriers(None, None, ports)
            assert (audit.classes is not None) == transitive
            if transitive:
                levels = {p: level for level, group in enumerate(audit.classes) for p in group}
                assert all((levels[i] <= levels[j]) == (signs[i][j] >= 0)
                           for i, j in product(ports, repeat=2))
                preorders += 1
            else:
                i, j, k = audit.witness
                assert min(signs[i][j], signs[j][k]) >= 0 and signs[k][i] > 0
                strict = min(signs[i][j], signs[j][k]) > 0
                assert audit.failure == ("strict cycle" if strict else "inconsistent tie")
        assert preorders == 75


def check_lazy_expansion():
    # Fourteen linked cyclopropanes give over 100,000 path nodes if expanded.
    # The nitrogen and carbon carrier roots decide Rule 1a immediately.
    for smiles in ("NCC", "NC" + "C1CC1" * 14):
        mol = from_smiles(smiles)
        for effective_mass in (False, True):
            reading = compare_carriers(mol, 1, (0, 2), max_nodes=2, max_steps=1,
                                       effective_mass=effective_mass)
            assert (reading.sign, reading.rule, reading.phase) == (1, "1a", "node")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_profiles()
    check_serializations()
    check_audit()
    check_lazy_expansion()
    print("Four-port preorder and lazy-expansion regressions passed.")
