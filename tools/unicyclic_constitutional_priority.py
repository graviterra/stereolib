"""Rule 1a ligand priorities at a ring carbon in an unlabelled saturated halocarbon.

RDKit supplies the molecular graph and explicit hydrogens. The priority algorithm
does not call a CIP labeller. Equal keys are constitutional ties.
"""

import argparse
from itertools import zip_longest

from rdkit import Chem

RowKey = tuple[tuple[int, ...], ...]
ATOMS = {1, 6, 9, 17, 35, 53}


def _graph(mol, root):
    if mol is None or not isinstance(root, int) or not 0 <= root < mol.GetNumAtoms():
        raise ValueError("expected a molecule and an in-range ring carbon index")
    m = Chem.Mol(mol)
    if any(
        a.HasQuery()
        or a.GetIsotope()
        or a.GetFormalCharge()
        or a.GetNumRadicalElectrons()
        or a.GetIsAromatic()
        or a.GetAtomicNum() not in ATOMS
        for a in m.GetAtoms()
    ):
        raise ValueError("expected unlabelled neutral saturated C/H/F/Cl/Br/I atoms")
    if any(
        b.HasQuery() or b.GetIsAromatic() or b.GetBondType() != Chem.BondType.SINGLE
        for b in m.GetBonds()
    ):
        raise ValueError("expected ordinary single bonds")
    Chem.SanitizeMol(m)
    if len(Chem.GetMolFrags(m)) != 1 or m.GetNumAtoms() != m.GetNumBonds():
        raise ValueError("expected one connected unicyclic molecule")
    rings = m.GetRingInfo().AtomRings()
    if (
        len(rings) != 1
        or root not in rings[0]
        or m.GetAtomWithIdx(root).GetAtomicNum() != 6
    ):
        raise ValueError("the specified root must be a carbon on the unique ring")
    m = Chem.AddHs(m)
    if any(
        a.GetNumRadicalElectrons()
        or a.GetDegree() != (4 if a.GetAtomicNum() == 6 else 1)
        for a in m.GetAtoms()
    ):
        raise ValueError("expected tetravalent carbons and monovalent terminal atoms")
    return m


def _combine(z: int, children: list[RowKey]) -> RowKey:
    """Canonicalize siblings by sphere order, keeping their contributions separate in each row."""
    children.sort(reverse=True)
    return ((z,),) + tuple(
        tuple(value for block in blocks for value in block)
        for blocks in zip_longest(*children, fillvalue=())
    )


def _arm_key(m, root, start):
    # Unroll only this arm. The unique cycle returns to root once on a ring arm.
    stack = [(root, start, False)]
    values = []
    while stack:
        parent, v, visited = stack.pop()
        if v == root:
            values.append(((6,), (0, 0, 0)))
            continue
        atom = m.GetAtomWithIdx(v)
        kids = [a.GetIdx() for a in atom.GetNeighbors() if a.GetIdx() != parent]
        if not visited and kids:
            stack.append((parent, v, True))
            stack.extend((v, k, False) for k in reversed(kids))
        else:
            children = values[-len(kids) :] if kids else []
            if kids:
                del values[-len(kids) :]
            values.append(_combine(atom.GetAtomicNum(), children))
    (key,) = values
    return key


def ligand_keys(mol, root: int) -> dict[int, RowKey]:
    """Map each neighbouring atom index to a Rule 1a key. Larger keys have priority.

    Implicit hydrogens receive the indices assigned by RDKit AddHs on this molecule.
    Atom indices, written ligand order and stereochemical marks do not enter keys.
    """
    m = _graph(mol, root)
    return {
        n.GetIdx(): _arm_key(m, root, n.GetIdx())
        for n in m.GetAtomWithIdx(root).GetNeighbors()
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("smiles")
    p.add_argument("root", type=int, help="zero-based carbon index in the input SMILES")
    args = p.parse_args()
    try:
        keys = ligand_keys(Chem.MolFromSmiles(args.smiles), args.root)
    except ValueError as e:
        p.error(str(e))
    for level, key in enumerate(sorted(set(keys.values()), reverse=True), 1):
        print(f"Priority group {level}:", *(i for i, k in keys.items() if k == key))


if __name__ == "__main__":
    main()
