"""Intact RDKit CIP labels for both geometries of 1,2-dialkylcycloalkenes.

The two ring carriers define the geometry throughout. The expected labels
record RDKit 2025.09.6 behaviour. Comparing another release intentionally tests for drift. They do not certify a nomenclature choice.
"""

from random import Random

import rdkit
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def cycloalkene(left, right, reverse_axis, together, ring=8, mask="00"):
    graph = Chem.RWMol()
    for _ in range(ring + left + right):
        graph.AddAtom(Chem.Atom(6))
    first, second = (1, 0) if reverse_axis else (0, 1)
    graph.AddBond(first, second, Chem.BondType.DOUBLE)
    for i in range(1, ring):
        graph.AddBond(i, (i + 1) % ring, Chem.BondType.SINGLE)
    start = ring
    for end, length in enumerate((left, right)):
        anchor = end
        for atom in range(start, start + length):
            graph.AddBond(anchor, atom, Chem.BondType.SINGLE)
            anchor = atom
        if mask[end] == "1":
            for _ in range(2):
                fluorine = graph.AddAtom(Chem.Atom(9))
                graph.AddBond(start, fluorine, Chem.BondType.SINGLE)
        start += length

    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    axis = mol.GetBondWithIdx(0)
    carriers = (ring - 1, 2)
    axis.SetStereoAtoms(carriers[first], carriers[second])
    axis.SetStereo(
        Chem.BondStereo.STEREOCIS if together else Chem.BondStereo.STEREOTRANS
    )
    return mol


def presentations(mol):
    order = list(range(mol.GetNumAtoms()))
    yield "original", Chem.Mol(mol)
    yield "reverse", Chem.RenumberAtoms(mol, order[::-1])
    Random(918).shuffle(order)
    yield "shuffle", Chem.RenumberAtoms(mol, order)


def directional_smiles(ring, mask, reverse_axis, together):
    arms = [
        "C" + ("(F)(F)" if flag == "1" else "") + "C" * (length - 1)
        for length, flag in zip((ring - 1, ring), mask)
    ]
    if reverse_axis:
        arms.reverse()
    mark = "\\" if together else "/"
    return "C1" + "C" * (ring - 3) + "/C(" + arms[0] + ")=C" + mark + "1" + arms[1]


def check_fluoro_panel():
    # Columns are forward and reversed axis, with ring carriers together/opposite.
    raw = {
        "00": ("EE", "ZZ"),
        "10": ("ZE", "EZ"),
        "01": ("EZ", "ZE"),
        "11": ("ZZ", "EE"),
    }
    for ring in range(3, 11):
        for mask, geometries in raw.items():
            for together, expected in zip((True, False), geometries):
                for rev, required in enumerate(expected):
                    graph = cycloalkene(ring - 1, ring, rev, together, ring, mask)
                    for view, mol in presentations(graph):
                        rdCIPLabeler.AssignCIPLabels(mol)
                        got = mol.GetBondWithIdx(0).GetProp("_CIPCode")
                        if got != required:
                            raise AssertionError((ring, mask, together, rev, view, got))
                    smi = directional_smiles(ring, mask, rev, together)
                    parsed = Chem.MolFromSmiles(smi)
                    (axis,) = (
                        b
                        for b in parsed.GetBonds()
                        if b.GetBondType() == Chem.BondType.DOUBLE
                    )
                    rdCIPLabeler.AssignCIPLabels(parsed)
                    code = (
                        axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None
                    )
                    if code != (required if ring >= 8 else None):
                        raise AssertionError((smi, required, code))
            print(
                f"ring={ring} CF2={mask} together={geometries[0]} opposite={geometries[1]}"
                f" SMILES={'assigned' if ring >= 8 else 'unassigned'}"
            )


def main():
    # Expected descriptors for together ring carriers in the two axis directions.
    cases = {
        (6, 6): "ZZ",
        (7, 7): "EE",
        (12, 12): "EE",
        (12, 11): "EE",
        (12, 1): "ZE",
        (1, 12): "EZ",
        (1, 1): "ZZ",
    }
    opposite = {"Z": "E", "E": "Z"}
    print(f"RDKit {rdkit.__version__}; ring carriers; forward/reversed axis")
    for (left, right), together_codes in cases.items():
        apart_codes = "".join(opposite[code] for code in together_codes)
        for together, expected in ((True, together_codes), (False, apart_codes)):
            for reverse_axis in (False, True):
                mol = cycloalkene(left, right, reverse_axis, together)
                for name, presented in presentations(mol):
                    rdCIPLabeler.AssignCIPLabels(presented)
                    axis = presented.GetBondWithIdx(0)
                    code = (
                        axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None
                    )
                    if code != expected[reverse_axis]:
                        raise AssertionError(
                            (left, right, together, reverse_axis, name, code)
                        )
        print(f"chains={left}/{right} together={together_codes} opposite={apart_codes}")


if __name__ == "__main__":
    main()
    check_fluoro_panel()
