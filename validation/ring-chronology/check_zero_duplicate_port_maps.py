"""Cross-check scalar isotope ties, alternate witness atoms, and reporter hands."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_isotope_order_reporter import build, build_carriers
from alkene_rule1a_reporter import from_smiles
from constitutional_port_tie import port_equality
from fresh_isotope_priority import compare_carriers
from check_isotope_mass_reversals import specimen


def check():
    for group, mass, tie in (("F", 19, True), ("I", 127, True), ("Cl", 37, False),
                              ("Br", 79, False), ("Cl", 35, False)):
        mol = from_smiles(f"C({group})([{mass}{group}])CO")
        pair = (1, 2)
        result = port_equality(mol, 0, pair, zero_duplicate_mass=True)
        assert (result.tie, result.image is not None, result.physical_mass_replay) == (tie, tie, False)
        assert (compare_carriers(mol, 0, pair, zero_duplicate_mass=True).sign == 0) == tie
    mol = from_smiles("O[C@@H](C=1C=CC=C[13CH]1)C=2[13CH]=CC=CC2")
    assert port_equality(mol, 1, (2, 8), zero_duplicate_mass=True).tie
    assert compare_carriers(mol, 1, (2, 8), zero_duplicate_mass=True).sign == 0
    mol = from_smiles("FC(Cl)(C(=C)C)C(=C)[12CH3]")
    eff = compare_carriers(mol, 1, (3, 6), effective_mass=True)
    zero = compare_carriers(mol, 1, (3, 6), zero_duplicate_mass=True)
    assert (zero.sign, zero.rule, zero.phase) == (eff.sign, eff.rule, eff.phase)
    assert (eff.sign, eff.first.atom, zero.first.atom, zero.second.atom) == (1, 4, 5, 8)
    for group in ("N", "O"):
        for mass in (0, 12, 13, 14):
            for frame in ("/", "@"):
                smi, root, ports, _ = specimen(group, mass, frame)
                mol = from_smiles(smi)
                sign = compare_carriers(mol, root, ports, zero_duplicate_mass=True).sign
                result = port_equality(mol, root, ports, zero_duplicate_mass=True)
                assert result.tie == (sign == 0) and not result.physical_mass_replay
                report = (build(mol, 1, root, zero_duplicate_mass=True, compact=True) if frame == "/"
                          else build_carriers(mol, root, ports, zero_duplicate_mass=True, compact=True))
                assert report.clockwise() == {0: None, 1: "R", -1: "S"}[sign]
    print("Monoisotopic ties, VS007, two decisive occurrence witnesses, and 16 reporter arms passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
