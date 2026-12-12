"""Move a methyl within each bicyclic unit of an indexed neutral hydrocarbon.

A short-bridge methyl (S) decides the ranking early. A backbone methyl (B)
leaves the return comparison decisive. Each local end exchange fixes every
atom outside the two bridges and preserves the specified endocyclic frame.
"""
import argparse
import json
import sys
from itertools import product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read


def assemble(positions, orientation):
    mol = Chem.RWMol()

    def carbon():
        return mol.AddAtom(Chem.Atom(6))

    def connect(a, b):
        mol.AddBond(a, b, Chem.BondType.SINGLE)

    last = carbon()  # Asymmetric terminal cap locates the first repeat.
    units = []
    for methyl, bit in zip(positions, orientation, strict=True):
        linker = carbon()
        connect(last, linker)
        last = linker
        u, v = carbon(), carbon()
        ends = (v, u) if bit else (u, v)
        mol.AddBond(*ends, Chem.BondType.DOUBLE)
        bridges = []
        for size in (7, 15):
            bridge = tuple(carbon() for _ in range(size))
            for a, b in zip((u, *bridge), (*bridge, v), strict=True):
                connect(a, b)
            bridges.append(bridge)
        short, long = bridges
        connect(long[7], linker)
        connect(short[3] if methyl == "S" else linker, carbon())
        units.append((u, v, short, long))
    Chem.SanitizeMol(mol)
    return mol.GetMol(), units


def configure(mol, units, geometry):
    copy = Chem.Mol(mol)
    for (u, v, short, _), opposite in zip(units, geometry, strict=True):
        bond = copy.GetBondBetweenAtoms(u, v)
        carriers = (short[0], short[-1])
        if bond.GetBeginAtomIdx() == v:
            carriers = carriers[::-1]
        bond.SetStereoAtoms(*carriers)
        bond.SetStereo(Chem.BondStereo.STEREOTRANS if opposite else Chem.BondStereo.STEREOCIS)
    Chem.SetDoubleBondNeighborDirections(copy)
    return copy


def verify_reflections(mol, units):
    # All atoms are unlabelled, neutral, closed-shell carbons. The explicit
    # permutation and adjacency check supply independent end-exchange witnesses.
    assert all((a.GetAtomicNum(), a.GetIsotope(), a.GetFormalCharge(), a.GetNumRadicalElectrons())
               == (6, 0, 0, 0) for a in mol.GetAtoms())
    assert all(a.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED for a in mol.GetAtoms())
    bonds = {(min(b.GetBeginAtomIdx(), b.GetEndAtomIdx()),
              max(b.GetBeginAtomIdx(), b.GetEndAtomIdx()), b.GetBondType()) for b in mol.GetBonds()}
    for u, v, short, long in units:
        image = list(range(mol.GetNumAtoms()))
        image[u], image[v] = v, u
        for bridge in (short, long):
            for a, b in zip(bridge, reversed(bridge), strict=True):
                image[a] = b
        assert sorted(image) == list(range(len(image)))
        assert {(min(image[a], image[b]), max(image[a], image[b]), order)
                for a, b, order in bonds} == bonds
        for a, b, small, _ in units:
            frame = a, b, small[0], small[-1]
            mapped = tuple(image[i] for i in frame)
            assert mapped in (frame, (b, a, small[-1], small[0]))


def measure(mol, units):
    frames = []
    for u, v, short, _ in units:
        bond = mol.GetBondBetweenAtoms(u, v)
        refs = tuple(bond.GetStereoAtoms())
        assert len(refs) == 2
        if bond.GetBeginAtomIdx() == v:
            refs = refs[::-1]
        state = bond.GetStereo()
        assert state in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ,
                         Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)
        opposite = state in (Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)
        frames.append(opposite ^ (refs[0] != short[0]) ^ (refs[1] != short[-1]))
    rdCIPLabeler.AssignCIPLabels(mol)
    labels = "".join(mol.GetBondBetweenAtoms(u, v).GetProp("_CIPCode") for u, v, _, _ in units)
    return tuple(frames), labels


def predicted(positions, bits):
    return "".join("E" if opposite ^ (position == "B") else "Z"
                   for position, opposite in zip(positions, bits, strict=True))


def smiles_round_trip(mol, units, geometry, expected):
    # RDKit records the writer's permutation; register the original indices
    # on reread without putting atom maps or other labels into the structure.
    text = Chem.MolToSmiles(mol, canonical=False, rootedAtAtom=0)
    order = json.loads(mol.GetProp("_smilesAtomOutputOrder"))
    back = Chem.RenumberAtoms(Chem.MolFromSmiles(text), [order.index(i) for i in range(len(order))])
    assert measure(back, units) == (geometry, expected)
    return text


def experiment(k, directory):
    masks = list(product((False, True), repeat=k))
    count = 0
    constitutions = set()
    for positions in product("SB", repeat=k):
        for orientation in masks:
            template, units = assemble(positions, orientation)
            if not any(orientation):
                verify_reflections(template, units)
                constitution = Chem.MolToSmiles(template, isomericSmiles=False)
                assert constitution not in constitutions
                constitutions.add(constitution)
                assert rdMolDescriptors.CalcMolFormula(template) == f"C{26*k+1}H{46*k+4}"
            for geometry in masks:
                mol = configure(template, units, geometry)
                expected = predicted(positions, geometry)
                assert measure(mol, units) == (geometry, expected), (positions, geometry, orientation)
                if not any(orientation):
                    text = smiles_round_trip(mol, units, geometry, expected)
                    if directory and k == 3 and not any(geometry):
                        (directory / ("".join(positions) + ".smi")).write_text(text + "\n")
                if k <= 2 and not any(orientation) and not any(geometry):
                    for (u, v, short, _), position in zip(units, positions, strict=True):
                        result = read(mol, bond_index=mol.GetBondBetweenAtoms(u, v).GetIdx())
                        assert result.descriptor == "Z"
                        assert all(e.rule == "1a" and e.sphere == (5 if position == "S" else 9)
                                   for e in result.ends)
                count += 1
    assert len(constitutions) == 2**k
    print(f"RDKit {rdBase.rdkitVersion}, {k} axes: {count} position/geometry/direction records, "
          f"{2**k} distinct label words on the all-cis constitutional series.", flush=True)


def large_examples(directory):
    rng = Random(2718)
    k = 64
    mixed = "".join(rng.choices("SB", k=k)), tuple(rng.choices((False, True), k=k))
    for positions, geometry in (("B"*k, (False,)*k), mixed):
        mask = tuple(rng.choices((False, True), k=k))
        for orientation in (mask, tuple(not bit for bit in mask)):
            mol, units = assemble(positions, orientation)
            verify_reflections(mol, units)
            assert rdMolDescriptors.CalcMolFormula(mol) == "C1665H2948"
            mol = configure(mol, units, geometry)
            word = predicted(positions, geometry)
            assert measure(mol, units) == (geometry, word)
            text = smiles_round_trip(mol, units, geometry, word)
            if directory and positions == "B"*k and orientation == mask:
                (directory / "64-sites-all-cis.smi").write_text(text + "\n")
        print(f"64 sites, {positions.count('B')} opposite letters, both complementary masks "
              "and their ordinary SMILES verified.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this replay.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-sites", choices=range(1, 6), type=int, default=3)
    parser.add_argument("--export", type=Path, help="save the eight all-cis triene SMILES")
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    for size in range(1, args.max_sites+1):
        experiment(size, args.export)
    large_examples(args.export)
