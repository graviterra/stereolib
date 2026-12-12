"""Name a fully specified cyclic O-linked aldohexopyranose directly from ordinary SMILES."""

from argparse import ArgumentParser

from mixed_cyclic_hexopyranose_name import mixed_cycle_name
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def _molecule(smiles: str) -> Chem.Mol:
    if not smiles or any(c.isspace() for c in smiles.strip()):
        raise ValueError(
            "A plain molecular SMILES without a title or CX extension is required."
        )
    params = Chem.SmilesParserParams()
    params.allowCXSMILES = False
    params.parseName = False
    params.removeHs = False
    mol = Chem.MolFromSmiles(smiles, params)
    if mol is None or not mol.GetNumAtoms():
        raise ValueError("A plain molecular SMILES is required.")
    for bond in mol.GetBonds():
        if bond.GetBondType() != Chem.BondType.SINGLE:
            raise ValueError("Only single bonds are supported.")
    for atom in mol.GetAtoms():
        if (
            atom.GetAtomicNum() not in (1, 6, 8)
            or atom.GetFormalCharge()
            or atom.GetNumRadicalElectrons()
            or atom.GetIsotope()
        ):
            raise ValueError("Expected neutral, ordinary-isotope C, H and O atoms.")
        if atom.GetAtomicNum() == 1 and (
            atom.GetDegree() != 1 or atom.GetNeighbors()[0].GetAtomicNum() not in (6, 8)
        ):
            raise ValueError("Explicit hydrogens must be attached to carbon or oxygen.")
        if atom.GetChiralTag() not in (
            Chem.ChiralType.CHI_UNSPECIFIED,
            Chem.ChiralType.CHI_TETRAHEDRAL_CW,
            Chem.ChiralType.CHI_TETRAHEDRAL_CCW,
        ):
            raise ValueError(
                "Only ordinary tetrahedral carbon stereochemistry is supported."
            )
        atom.SetAtomMapNum(0)
        if atom.HasProp("_CIPCode"):
            atom.ClearProp("_CIPCode")
    mol = Chem.RemoveHs(mol)
    if len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("A single connected molecule is required.")
    return mol


def _chains(mol: Chem.Mol) -> list[tuple[int, ...]]:
    """Follow each C–C path from its dioxygenated end; every carbon must occur once."""
    carbon = {
        a.GetIdx(): [b.GetIdx() for b in a.GetNeighbors() if b.GetAtomicNum() == 6]
        for a in mol.GetAtoms()
        if a.GetAtomicNum() == 6
    }
    starts = [
        i
        for i, nbr in carbon.items()
        if len(nbr) == 1 and mol.GetAtomWithIdx(i).GetDegree() == 3
    ]
    chains = []
    visited = set()
    for start in starts:
        path = []
        prev = None
        i = start
        while True:
            if i in visited:
                raise ValueError(
                    "The carbon components must be separate, oriented C1–C6 paths."
                )
            visited.add(i)
            path.append(i)
            onward = [j for j in carbon[i] if j != prev]
            if not onward:
                break
            if len(onward) != 1 or len(path) >= 6:
                raise ValueError(
                    "A branched or extended carbon chain lies outside the scaffold."
                )
            prev, i = i, onward[0]
        if len(path) != 6 or any(
            mol.GetAtomWithIdx(j).GetTotalNumHs() != (2 if c == 6 else 1)
            for c, j in enumerate(path, 1)
        ):
            raise ValueError("Expected one H at C1–C5 and two at C6 on each residue.")
        chains.append(tuple(path))
    if visited != carbon.keys() or len(chains) < 2:
        raise ValueError("Expected at least two complete six-carbon residues.")
    return chains


def _cycle(mol: Chem.Mol, chains: list[tuple[int, ...]]) -> tuple[list[int], list[int]]:
    position = {
        i: (res, c) for res, chain in enumerate(chains) for c, i in enumerate(chain, 1)
    }
    ring_oxygen = set()
    successor = {}
    incoming = {}
    for oxygen in (a for a in mol.GetAtoms() if a.GetAtomicNum() == 8):
        if any(a.GetIdx() not in position for a in oxygen.GetNeighbors()):
            raise ValueError("Each oxygen must be bonded only to residue carbons.")
        ends = sorted(
            (position[a.GetIdx()] for a in oxygen.GetNeighbors()), key=lambda p: p[1]
        )
        if not ends or oxygen.GetTotalNumHs() != 2 - len(ends):
            raise ValueError("Invalid oxygen valence or hydrogen count.")
        r, c = ends[0]
        if len(ends) == 1 and c in (2, 3, 4, 6):
            continue
        if len(ends) != 2 or c != 1:
            raise ValueError(
                "Expected a hydroxyl, C1–O5–C5 ring closure or a glycosidic O."
            )
        target, slot = ends[1]
        if r == target and slot == 5 and r not in ring_oxygen:
            ring_oxygen.add(r)
        elif (
            r != target
            and slot in (2, 3, 4, 6)
            and r not in successor
            and target not in incoming
        ):
            successor[r] = target
            incoming[target] = slot
        else:
            raise ValueError(
                "The glycosidic bridges must form an unbranched directed cycle."
            )
    all_residues = set(range(len(chains)))
    if not (ring_oxygen == successor.keys() == incoming.keys() == all_residues):
        raise ValueError(
            "Each residue needs one ring oxygen, one donor and one acceptor."
        )
    order = [0]
    while len(order) < len(chains):
        order.append(successor[order[-1]])
    if set(order) != all_residues or successor[order[-1]] != 0:
        raise ValueError("The bridges must form a single cycle.")
    return order, [incoming[i] for i in order]


def cyclic_residue_backbone(mol: Chem.Mol):
    """Identify the oriented C1–C6 chains and their incoming glycosidic locants."""
    chains = _chains(mol)
    order, slots = _cycle(mol, chains)
    return [chains[i] for i in order], slots


def name_cyclic_aldose(smiles: str) -> str:
    """Return a substitutive name for a single fully stereospecified 1→2/3/4/6 cycle."""
    mol = _molecule(smiles)
    chains, slots = cyclic_residue_backbone(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    words = []
    for chain in chains:
        word = []
        for carbon in chain[:5]:
            atom = mol.GetAtomWithIdx(carbon)
            if not atom.HasProp("_CIPCode") or atom.GetProp("_CIPCode") not in (
                "R",
                "S",
            ):
                raise ValueError(
                    "Every C1–C5 configuration must be specified as absolute tetrahedral stereo."
                )
            word.append(atom.GetProp("_CIPCode"))
        words.append("".join(word))
    return mixed_cycle_name(slots, words)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    args = parser.parse_args()
    try:
        print(name_cyclic_aldose(args.smiles))
    except ValueError as exc:
        parser.exit(2, f"{exc}\n")
