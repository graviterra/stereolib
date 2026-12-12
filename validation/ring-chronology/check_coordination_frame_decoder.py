"""Read all 53 SP/TB/OH configurations against a distinct-ligand @1 geometric oracle."""

import sys
from itertools import permutations
from pathlib import Path

from rdkit import Chem, rdBase

from check_coordination_observation_fibres import LIGANDS, rotation_group, smiles
from check_tris_chelate_handedness import SITES as OH_SITES, branch_record, code, dot, scores

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from coordination_frames import coordination_kind, decode_coordination_frame, proper_site_permutations


def parse(text):
    mol = Chem.MolFromSmiles(text)
    assert mol is not None, text
    return mol


def center(mol):
    atom, = (a for a in mol.GetAtoms() if a.GetDegree() > 1)
    return atom


def normalize(frame, group):
    return min(tuple(frame[i] for i in p) for p in group)


def read(mol, kind, group):
    atom = center(mol)
    assert coordination_kind(atom) == kind
    frame = decode_coordination_frame(atom)
    assert set(frame) == {n.GetIdx() for n in atom.GetNeighbors()}
    return normalize(tuple(mol.GetAtomWithIdx(i).GetAtomicNum() for i in frame), group)


def closure(kind, order, descriptor):
    # Ring digits appear at the center in port order; write disconnected donor
    # fragments in reverse order and close each ring on its donor side.
    n = len(order)
    metal = {"SP": "Pt", "TB": "P", "OH": "Pt"}[kind]
    charge = {"SP": "+2", "TB": "", "OH": "+4"}[kind]
    bond = "" if kind == "TB" else "->"
    return (f"[{metal}@{kind}{descriptor}{charge}]" + ''.join(str(i+1) for i in range(n))
            + ''.join(f".{LIGANDS[kind][order[i]]}{bond}{i+1}" for i in reversed(range(n))))


def verify(kind, configurations):
    group = rotation_group(kind)
    assert set(group) == set(proper_site_permutations(kind))
    orders = list(permutations(range(len(LIGANDS[kind]))))
    reference = {}
    for order in orders:
        mol = parse(smiles(kind, order))
        # A configuration-1 SMILES directly states this physical frame, from
        # incoming ligand through branches to the trailing ligand. No parsed
        # _chiralPermutation or decoder is used to form the reference.
        frame = tuple(n.GetAtomicNum() for n in center(mol).GetNeighbors())
        assert frame == tuple(parse(LIGANDS[kind][i]).GetAtomWithIdx(0).GetAtomicNum()
                              for i in order)
        key = Chem.MolToSmiles(mol, canonical=True, isomericSmiles=True)
        assert reference.setdefault(key, normalize(frame, group)) == normalize(frame, group)
    assert len(reference) == len(set(reference.values())) == configurations
    for descriptor in range(1, configurations+1):
        for order in orders:
            mol = parse(smiles(kind, order, descriptor))
            key = Chem.MolToSmiles(mol, canonical=True, isomericSmiles=True)
            expected = reference[key]
            assert read(mol, kind, group) == expected
            ring = parse(closure(kind, order, descriptor))
            assert read(ring, kind, group) == expected
            if order == orders[0]:
                reverse = list(reversed(range(mol.GetNumAtoms())))
                assert read(Chem.RenumberAtoms(mol, reverse), kind, group) == expected
                assert read(parse(key), kind, group) == expected
    print(f"{kind}: {configurations} configurations x {len(orders)} explicit ligand orders x "
          f"2 SMILES syntaxes; group order {len(group)}. Also canonical rereads and renumberings.")


def real_cycles():
    def read_hand(mol):
        metal, = (a for a in mol.GetAtoms() if a.GetAtomicNum() == 27)
        frame = decode_coordination_frame(metal)
        pairs = []
        for rooted, idx in enumerate(frame):
            carbon, = (a for a in mol.GetAtomWithIdx(idx).GetNeighbors() if a.GetAtomicNum() == 6)
            other_c, = (a for a in carbon.GetNeighbors() if a.GetAtomicNum() == 6)
            other_n, = (a for a in other_c.GetNeighbors() if a.GetAtomicNum() == 7)
            partner = frame.index(other_n.GetIdx())
            if rooted < partner:
                pairs.append((OH_SITES[rooted], OH_SITES[partner]))
        assert len(pairs) == 3
        return scores(pairs)[0]

    for order in permutations(range(6)):
        edges = list(zip(order[::2], order[1::2], strict=True))
        pairs = [(OH_SITES[i], OH_SITES[j]) for i, j in edges]
        if any(dot(a, b) for a, b in pairs):
            continue
        expected = scores(pairs)[0]
        for text in (code(edges), branch_record(edges)):
            mol = parse(text)
            assert read_hand(mol) == read_hand(parse(Chem.MolToSmiles(mol))) == expected
    print("Three actual chelate cycles: 384 donor/chelate orders x 2 syntaxes and canonical rereads.")


def controls():
    def rejects(atom):
        try:
            decode_coordination_frame(atom)
        except ValueError:
            return
        raise AssertionError("decoder accepted a missing slot, virtual H, or unknown order")

    mol = parse(smiles("OH", range(6)))
    atom = center(mol)
    atom.ClearProp("_chiralPermutation")
    rejects(atom)
    for invalid in (0, 31):
        atom.SetUnsignedProp("_chiralPermutation", invalid)
        rejects(atom)
    atom.SetUnsignedProp("_chiralPermutation", 1)
    atom.SetNumExplicitHs(1)
    rejects(atom)
    atom.SetNumExplicitHs(0)
    editable = Chem.RWMol(mol)
    editable.RemoveBond(atom.GetIdx(), atom.GetNeighbors()[0].GetIdx())
    rejects(editable.GetAtomWithIdx(atom.GetIdx()))
    rejects(parse("C").GetAtomWithIdx(0))
    print("Rejected missing, zero and out-of-range orders, untagged atoms, virtual H and vacancies.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to retain verification assertions.")
    if not Chem.GetAllowNontetrahedralChirality():
        raise SystemExit("Enable non-tetrahedral stereo perception for this replay.")
    print("RDKit", rdBase.rdkitVersion, flush=True)
    for geometry, size in (("SP", 3), ("TB", 20), ("OH", 30)):
        verify(geometry, size)
    real_cycles()
    controls()
