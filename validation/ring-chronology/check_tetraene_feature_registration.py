"""Round-trip a pair of C16 tetraenes whose three features require one common registration.

G retains E/Z of the ring carbon arms, C retains 13C on selected vinyl pairs,
D retains D on their two vinyl hydrogen sites. Dropping G leaves the bonds
unassigned. Dropping C or D restores ordinary isotope composition. No maps,
InChI AuxInfo or private properties are needed to read a projection.

python3 validation/ring-chronology/check_tetraene_feature_registration.py
Use --export DIR for the 16 structures as SDF, isomeric SMILES and Standard InChI.
"""
import argparse
import csv
from itertools import combinations
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi, rdMolDescriptors

LEFT = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
RIGHT = tuple(tuple(1 - bit for bit in site) for site in LEFT)
MASKS = tuple("".join(m) for n in range(4) for m in combinations("GCD", n))
ACTIONS = tuple((sign, k) for sign in (1, -1) for k in range(4))


def build(sites, mask):
    mol = Chem.RWMol()
    for i in range(16):
        atom = Chem.Atom(6)
        if "C" in mask and i % 4 < 2 and sites[i // 4][1]:
            atom.SetIsotope(13)
        mol.AddAtom(atom)
    for i in range(16):
        mol.AddBond(i, (i + 1) % 16, Chem.BondType.DOUBLE if i % 4 == 0 else Chem.BondType.SINGLE)
    if "D" in mask:
        for j, (_, _, deuterium) in enumerate(sites):
            if deuterium:
                for i in (4 * j, 4 * j + 1):
                    hydrogen = Chem.Atom(1)
                    hydrogen.SetIsotope(2)
                    mol.AddBond(i, mol.AddAtom(hydrogen), Chem.BondType.SINGLE)
    Chem.SanitizeMol(mol)
    if "G" in mask:
        for j, (geometry, _, _) in enumerate(sites):
            i = 4 * j
            bond = mol.GetBondBetweenAtoms(i, i + 1)
            bond.SetStereoAtoms((i - 1) % 16, i + 2)
            bond.SetStereo(Chem.BondStereo.STEREOTRANS if geometry else Chem.BondStereo.STEREOCIS)
        Chem.SetDoubleBondNeighborDirections(mol)
    return mol.GetMol()


def actions(rows):
    return {(sign, k): tuple(rows[(sign * i + k) % 4] for i in range(4)) for sign, k in ACTIONS}


def projected(sites, mask):
    return tuple((g if "G" in mask else None, c if "C" in mask else 0, d if "D" in mask else 0)
                 for g, c, d in sites)


def cycle_orders(mol):
    """All walks of the carbon cycle compatible with the four-double-bond template."""
    carbon = {a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 6}
    assert len(carbon) == 16 and mol.GetNumBonds() == mol.GetNumAtoms()
    for atom in mol.GetAtoms():
        assert atom.GetFormalCharge() == atom.GetNumRadicalElectrons() == atom.GetAtomMapNum() == 0
        if atom.GetIdx() not in carbon:
            assert (atom.GetAtomicNum(), atom.GetIsotope(), atom.GetDegree()) == (1, 2, 1)
            assert atom.GetNeighbors()[0].GetIdx() in carbon
            assert atom.GetBonds()[0].GetBondType() == Chem.BondType.SINGLE
    neighbors = {i: {a.GetIdx() for a in mol.GetAtomWithIdx(i).GetNeighbors()} & carbon for i in carbon}
    assert all(len(ns) == 2 for ns in neighbors.values())
    for first, choices in neighbors.items():
        for second in choices:
            order = [first, second]
            while len(order) < 16:
                following, = neighbors[order[-1]] - {order[-2]}
                order.append(following)
            assert len(set(order)) == 16 and first in neighbors[order[-1]]
            if all(mol.GetBondBetweenAtoms(idx, order[(i + 1) % 16]).GetBondType() ==
                   (Chem.BondType.DOUBLE if i % 4 == 0 else Chem.BondType.SINGLE)
                   for i, idx in enumerate(order)):
                yield order


def read_site(mol, order, i):
    ends = [mol.GetAtomWithIdx(idx) for idx in order[i:i + 2]]
    isotopes = [atom.GetIsotope() for atom in ends]
    assert isotopes[0] == isotopes[1] and isotopes[0] in (0, 13)
    deuterium = [sum(a.GetAtomicNum() == 1 for a in atom.GetNeighbors()) for atom in ends]
    assert deuterium[0] == deuterium[1] and deuterium[0] in (0, 1)
    assert all(atom.GetTotalNumHs() + d == 1 for atom, d in zip(ends, deuterium))
    for j in (i + 2, i + 3):
        atom = mol.GetAtomWithIdx(order[j])
        assert (atom.GetIsotope(), atom.GetTotalNumHs(), atom.GetDegree()) == (0, 2, 2)

    bond = mol.GetBondBetweenAtoms(ends[0].GetIdx(), ends[1].GetIdx())
    stereo = bond.GetStereo()
    trans = None
    if stereo not in (Chem.BondStereo.STEREONONE, Chem.BondStereo.STEREOANY):
        assert stereo in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ,
                          Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)
        refs = tuple(bond.GetStereoAtoms())
        if bond.GetBeginAtomIdx() != ends[0].GetIdx():
            refs = refs[::-1]
        ring_neighbors = (order[(i - 1) % 16], order[i + 2])
        same_face = stereo in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ)
        for atom, ref, ring_ref in zip(ends, refs, ring_neighbors, strict=True):
            assert mol.GetBondBetweenAtoms(atom.GetIdx(), ref).GetBondType() == Chem.BondType.SINGLE
            if ref != ring_ref:
                assert mol.GetAtomWithIdx(ref).GetAtomicNum() == 1
                same_face = not same_face
        trans = int(not same_face)
    return trans, int(isotopes[0] == 13), deuterium[0]


def read_orbit(mol):
    orders = list(cycle_orders(mol))
    assert len(orders) == 8
    return {tuple(read_site(mol, order, i) for i in range(0, 16, 4)) for order in orders}


def standard(mol, mask):
    value, code, message, _, _ = rdinchi.MolToInchi(mol)
    assert value.startswith("InChI=1S/C16H24/")
    if "G" in mask:
        assert (code, message) == (0, "")
    else:
        assert (code, message) == (1, "Omitted undefined stereo")
    return value


def representations(mol, mask):
    inchi = standard(mol, mask)
    record, code, message, _ = rdinchi.InchiToMol(inchi)
    assert record is not None and (code, message) == (0, "")
    smiles = Chem.MolToSmiles(mol)
    block = Chem.MolToV3KMolBlock(mol)
    return ((inchi, smiles, block), (record, Chem.MolFromSmiles(smiles), Chem.MolFromMolBlock(block)))


def check_input(sites, mask):
    mol = build(sites, mask)
    source = None
    orbit = set(actions(projected(sites, mask)).values())
    formula = ("C12[13C]4" if "C" in mask else "C16") + ("H20D4" if "D" in mask else "H24")
    rng = Random(719)
    for candidate in (mol, Chem.RenumberAtoms(mol, rng.sample(range(mol.GetNumAtoms()), mol.GetNumAtoms()))):
        encoded, decoded = representations(candidate, mask)
        if source is None:
            source = encoded
        else:
            assert source[:2] == encoded[:2]  # InChI and canonical isomeric SMILES.
        for record in (candidate, *decoded):
            assert record is not None and read_orbit(record) == orbit
            assert rdMolDescriptors.CalcMolFormula(record, separateIsotopes=True) == formula
            assert standard(record, mask) == source[0]
    return source, formula


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Requires assertions enabled.")
    rows, blocks, smiles_rows = [], [], []
    print(f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}")
    for mask in MASKS:
        data = []
        left, right = projected(LEFT, mask), projected(RIGHT, mask)
        witnesses = [action for action, sequence in actions(right).items() if sequence == left]
        for label, sites in (("L", LEFT), ("R", RIGHT)):
            (inchi, smiles, block), formula = check_input(sites, mask)
            name = f"{label}-{mask or 'none'}"
            blocks.append(name + "\n" + block.split("\n", 1)[1] + "$$$$\n")
            smiles_rows.append(f"{smiles}\t{name}\n")
            rows.append((mask or "-", label, formula, smiles, inchi))
            data.append((inchi, smiles))
        assert bool(witnesses) == (len(mask) < 3)
        assert (data[0][0] == data[1][0]) == bool(witnesses)
        assert (data[0][1] == data[1][1]) == bool(witnesses)
        if len(mask) == 2:
            assert len(witnesses) == 1
        print(f"{mask or '-'}  {formula}  L/R match={bool(witnesses)}  site maps (sign,k)={witnesses}")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        (args.export / "tetraene.sdf").write_text("".join(blocks))
        (args.export / "tetraene.smi").write_text("".join(smiles_rows))
        with (args.export / "tetraene.tsv").open("w", newline="") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerow(("features", "side", "formula", "smiles", "standard_inchi"))
            writer.writerows(rows)


if __name__ == "__main__":
    main()
