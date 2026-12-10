"""Compare the normalized and explicitly localized reporters on neutral azacyclooctatetraenes.

--queries emits physical source and acyclic reporter comparisons for the stock
Centres IsotopeStageOracle. Its input describes elements, isotopes, single and
multiple bonds, and root/ports, independently of the Python fractional table.
"""
import argparse
from contextlib import nullcontext
from pathlib import Path
import sys

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_isotope_order_reporter import PhysicalMassComparison, build, build_carriers
from alkene_rule1a_reporter import compare, compare_carriers, from_smiles
from check_bond_order_fibres import attached_pair, ring
from check_crossed_origin_isotopes import query
from check_oxygen_origin_returns import specimen
from neutral_mancude import atom_fractions

HAND = {-1: "S", 0: None, 1: "R"}


def compare_mass(out, name, m, focus, ports, before, after):
    for direction, order in ((1, ports), (-1, ports[::-1])):
        upper = compare_carriers(m, focus, order, origins=True)
        expected = before * direction
        assert upper.clockwise == HAND[expected], (name, upper, expected)
        for compact in (False, True):
            built = build_carriers(m, focus, order, compact=compact)
            assert built.clockwise() == HAND[direction * after], (name, order, compact)
            if out:
                query(out, f"{name}-reporter-{direction}-{compact}", built.molecule, 0, 3, 4,
                      expected, direction * after)
        if out:
            query(out, f"{name}-source-{direction}", m, focus, *order, expected, direction * after)


def aza_cases(out):
    for site in (1, 2, 4, 5, 6, 7):
        arms = [ring(8, phase, (0, 3), nitrogen=site) for phase in (0, 1)]
        m, offsets, ports = attached_pair(*arms, 8)
        assert compare_carriers(m, 1, ports, localized=True).status == "strict"
        assert compare_carriers(m, 1, ports).status == "rule_1a_tie"
        assert build_carriers(m, 1, ports, localized=True).clockwise() in ("R", "S")
        compare_mass(out, f"aza-{site}", m, 1, ports, 0, 0)
        for isotope, expected in ((14, -1), (15, 1)):
            labelled = Chem.Mol(m)
            labelled.GetAtomWithIdx(offsets[0] + site).SetIsotope(isotope)
            compare_mass(out, f"aza-{site}-N{isotope}", labelled, 1, ports, 0, expected)

    # Different positions for the nitrogen genuinely distinguish the two constitutions.
    a, b = ring(8, 0, (0, 3), nitrogen=1), ring(8, 1, (0, 3), nitrogen=2)
    m, _, ports = attached_pair(a, b, 8)
    assert compare_carriers(m, 1, ports).sphere == 3
    compare_mass(out, "aza-position", m, 1, ports, 1, 1)

    # Put a hydroxyl on the equivalent second methyl at both arms. Read the
    # oxygen mass scale in the presence of the fractional ring-copy alphabet.
    a, b = [ring(8, phase, (0, 3), nitrogen=2) for phase in (0, 1)]
    m, offsets, ports = attached_pair(a, b, 8)
    for isotope, expected in ((16, -1), (17, 1), (18, 1)):
        oxygenated = Chem.RWMol(m)
        for i in range(2):
            oxygen = Chem.Atom(8)
            if i == 0:
                oxygen.SetIsotope(isotope)
            oxygenated.AddBond(offsets[i] + 9, oxygenated.AddAtom(oxygen), Chem.BondType.SINGLE)
        ox = oxygenated.GetMol()
        Chem.SanitizeMol(ox)
        compare_mass(out, f"oxygen-{isotope}", ox, 1, ports, 0, expected)


def fused_rings(out):
    # A 12-membered alternating perimeter with a 0--6 chord makes two fused
    # seven-membered rings. The bridgehead averages three ring neighbours.
    for sites, numerator in (((1,), 19), ((1, 11), 20)):
        arms = []
        for phase in (0, 1):
            rw = Chem.RWMol(ring(12, phase, (3,), nitrogen=sites))
            rw.AddBond(0, 6, Chem.BondType.SINGLE)
            arm = rw.GetMol()
            Chem.SanitizeMol(arm)
            assert atom_fractions(arm)[0] == (numerator, 3)
            arms.append(arm)
        m, offsets, ports = attached_pair(*arms, 12)
        compare_mass(out, f"fused-{numerator}-over-3", m, 1, ports, 0, 0)
        m.GetAtomWithIdx(offsets[0]).SetIsotope(13)
        compare_mass(out, f"fused-{numerator}-over-3-C13", m, 1, ports, 0, 1)


def mixed_origin(out):
    _, m, focus, ports = specimen(5, "outer", "/")
    for phase, port in enumerate(ports):
        arm = ring(8, phase, (0, 3), nitrogen=2)
        offset = m.GetNumAtoms()
        rw = Chem.RWMol(Chem.CombineMols(m, arm))
        rw.AddBond(port, offset + 8, Chem.BondType.SINGLE)
        m = rw.GetMol()
        Chem.SanitizeMol(m)
    # The later isotope favours the losing port. Only origin comparison
    # gives the winner before Rule 2. Exercise alkene and explicit-port APIs.
    ring_oxygen = next(a for a in m.GetAtomWithIdx(ports[1]).GetNeighbors() if a.GetAtomicNum() == 8)
    ring_oxygen.SetIsotope(18)
    rule = compare(m, 1, focus, origins=True)
    assert (rule.status, rule.sphere, rule.senior) == ("strict_centres_1b", 13, ports[0])
    assert build(m, 1, focus).clockwise() == "R"
    compare_mass(out, "mixed-origin", m, focus, ports, 1, 1)


def integer_copy_guard():
    # A disconnected nitrogen ring enables stock averaging in both quinones.
    # The carbonyls then emit (C) in Rule 1a but still carry physical oxygen
    # for Rule 2. The linker transfers; moving 13C to the adjacent ring CH
    # makes the source prefer the opposite arm.
    m = from_smiles("BrC(Cl)(CC1=CC(=O)C=CC1=O)CC1=CC(=O)C=CC1=O.n1ccccc1")
    ports = tuple(n.GetIdx() for n in m.GetAtomWithIdx(1).GetNeighbors() if n.GetAtomicNum() == 6)
    assert build_carriers(m, 1, ports).clockwise() is None
    m.GetAtomWithIdx(ports[0]).SetIsotope(13)
    assert build_carriers(m, 1, ports).clockwise() == "R"
    m.GetAtomWithIdx(ports[0]).SetIsotope(0)
    m.GetAtomWithIdx(9).SetIsotope(13)
    try:
        build_carriers(m, 1, ports)
    except PhysicalMassComparison as exc:
        assert (exc.reading.rule, exc.reading.sign) == ("2", -1)
    else:
        raise AssertionError("An unrepresentable stock duplicate mass was accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--queries", type=Path)
    args = parser.parse_args()
    with args.queries.open("w") if args.queries else nullcontext() as out:
        aza_cases(out)
        fused_rings(out)
        mixed_origin(out)
    integer_copy_guard()
    print("Checked six aza-ring ties, fused thirds, isotope scales, strict constitution, mixed origins and integer-copy admission.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
