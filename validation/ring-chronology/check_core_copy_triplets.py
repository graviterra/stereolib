"""Three constitutionally distinct ring alkenes with equal formula and local stereo."""

import argparse
from io import StringIO
from pathlib import Path

from check_core_copy_diagonal import jmol_measure, molecule
from check_two_ring_alkene_hands import observed, read, stock_row
from rdkit import Chem
from rdkit.Chem import rdMolDescriptors


def rooted_fragment(mol, root, radius):
    explicit = Chem.AddHs(mol)
    Chem.SetDoubleBondNeighborDirections(explicit)
    # Mark the focus and the two physical donor incidences of the alkene
    # geometry so canonical traversal cannot disguise a carrier interchange.
    (bond,) = [
        b for b in explicit.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE
    ]
    explicit.GetAtomWithIdx(root).SetAtomMapNum(1)
    for i, carrier in enumerate(bond.GetStereoAtoms(), start=2):
        explicit.GetAtomWithIdx(carrier).SetAtomMapNum(i)
    distances = Chem.GetDistanceMatrix(explicit)
    partner = bond.GetOtherAtomIdx(root)
    ball = [
        i
        for i in range(explicit.GetNumAtoms())
        if min(distances[root, i], distances[partner, i]) <= radius
    ]
    return Chem.MolFragmentToSmiles(explicit, ball, rootedAtAtom=root)


def check(folder, jar, sources):
    folder.mkdir(exist_ok=True, parents=True)
    modes = ("full", "suppressed", "consensus")
    probes = []
    stock = StringIO()
    rows = []
    for p in (2, 3, 4, 6, 8, 12, 16):
        keys = set()
        models = set()
        for q, tail, expected in (
            (p - 2, 3, ("seqTrans", "seqTrans", "seqTrans")),
            (p, 2, ("seqCis", "seqTrans", None)),
            (p + 2, 1, ("seqCis", "seqCis", "seqCis")),
        ):
            mol, ends, _ = molecule(p, q, 1, tail=tail)
            axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
            name = f"p{p}-q{q}-t{tail}"
            formula = rdMolDescriptors.CalcMolFormula(mol)
            assert formula == f"C{4 * p + 15}H{8 * p + 26}ClFO2"
            keys.add(rooted_fragment(mol, ends[1], 2 * p - 1))
            Chem.SetDoubleBondNeighborDirections(mol)
            smiles = Chem.MolToSmiles(mol)
            models.add(smiles)
            answers = tuple(
                read(mol, bond_index=axis, core_copies=mode) for mode in modes
            )
            assert tuple(result.descriptor for result in answers) == expected, (
                name,
                answers,
            )
            for result in answers:
                endpoint = next(e for e in result.ends if e.atom == ends[1])
                if result.descriptor:
                    assert (endpoint.rule, endpoint.sphere) == ("5", p + 1)
                else:
                    assert endpoint.senior is None
            wire = "e" if expected[1] == "seqTrans" else "z"
            assert observed(mol, axis) == wire
            stock_row(stock, name, mol, ends, wire)
            rows.append((name, 2 * p + 6, 2 * p - 1, formula, *expected, wire, smiles))
            if p == 2:
                probes.append((name, mol, ends, True))
        assert len(keys) == 1 and len(models) == 3
    results = jmol_measure(folder, probes, jar, sources)
    for name, mol, ends, _ in probes:
        wire = observed(mol, mol.GetBondBetweenAtoms(*ends).GetIdx())
        assert results[name] == (wire, wire, "5")
    with (folder / "structures.tsv").open("w") as out:
        print(
            "case",
            "ring-size",
            "shared-radius",
            "formula",
            *modes,
            "RDKit",
            "SMILES",
            sep="\t",
            file=out,
        )
        for row in rows:
            print(*("-" if v is None else v for v in row), sep="\t", file=out)
    (folder / "stock.tsv").write_text(stock.getvalue())
    with Chem.SDWriter(str(folder / "three-isomers.sdf")) as writer:
        for name, _, _, _ in probes:
            mol = Chem.MolFromMolFile(str(folder / f"{name}.mol"), removeHs=False)
            assert mol is not None
            mol.SetProp("_Name", name)
            (row,) = [r for r in rows if r[0] == name]
            for key, value in zip(modes, row[4:7], strict=True):
                mol.SetProp(key, value or "withheld")
            writer.write(mol)
    print(
        f"{len(rows) // 3} same-formula triplets. Explicit-H rooted fragments agree through radius 31 in the largest."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("output", "jmol", "sources"):
        parser.add_argument(field, type=Path)
    args = parser.parse_args()
    check(args.output.resolve(), args.jmol, args.sources)
