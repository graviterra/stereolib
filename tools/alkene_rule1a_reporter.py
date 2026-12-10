"""Certify a fresh-root hydrocarbon alkene comparison by ordinary acyclic tetrahedral CIP.

Bond and atom indices follow the parsed SMILES, retaining literal [H]. Implicit H
atoms get appended indices in the reported ports. A tie exhausts Rule 1a only.
The returned reporter SMILES encodes the clockwise comparison frame. Neither the
probe nor a strict endpoint order asserts that a physical alkene geometry exists.
"""
import argparse
from dataclasses import asdict, dataclass
import json

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


@dataclass(frozen=True)
class Result:
    status: str
    ports: tuple[int, int]
    sphere: int
    senior: int | None = None
    clockwise: str | None = None
    reporter_smiles: str | None = None


class ReporterLimit(ValueError):
    """The requested reporter exceeds the atom budget."""


def _probe(mol, focus, ports, depth, max_atoms):
    rw = Chem.RWMol()
    root = rw.AddAtom(Chem.Atom(6))

    def attach(parent, z):
        if rw.GetNumAtoms() >= max_atoms:
            raise ReporterLimit("Reporter atom budget exhausted")
        node = rw.AddAtom(Chem.Atom(z))
        rw.AddBond(parent, node, Chem.BondType.SINGLE)
        return node

    attach(root, 35)
    attach(root, 1)
    pending = []
    for port in ports:
        node = attach(root, 9 if mol.GetAtomWithIdx(port).GetAtomicNum() == 1 else 14)
        pending.append((node, (focus, port)))
    exhausted = True
    while pending:
        node, path = pending.pop()
        atom = mol.GetAtomWithIdx(path[-1])
        if atom.GetAtomicNum() == 1:
            continue
        if len(path) - 1 == depth:
            exhausted = False
            continue
        for bond in atom.GetBonds():
            other = bond.GetOtherAtom(atom)
            idx = other.GetIdx()
            z = 9 if other.GetAtomicNum() == 1 else 14
            if idx != path[-2]:
                child = attach(node, z)
                if idx not in path:
                    pending.append((child, (*path, idx)))
            for _ in range(int(bond.GetBondTypeAsDouble()) - 1):
                attach(node, z)
    probe = rw.GetMol()
    Chem.SanitizeMol(probe)
    return probe, exhausted


def compare(mol, bond_index, focus, *, max_depth=32, max_atoms=100_000):
    """Stop at the first unequal sphere, a complete tie, or an explicit search limit."""
    if mol is None or not 0 <= bond_index < mol.GetNumBonds():
        raise ValueError("Expected a valid molecule and bond index")
    if min(max_depth, max_atoms) < 1:
        raise ValueError("Depth and atom budgets must be positive")
    # Clear representation details through H expansion. The probe uses only Z,
    # bond multiplicity and path membership. Isotopes and stereo do not enter 1a.
    m = Chem.Mol(mol)
    Chem.SanitizeMol(m)
    m = Chem.AddHs(m)
    if any(a.GetAtomicNum() not in (1, 6) or a.GetFormalCharge() or a.GetNumRadicalElectrons()
           or a.GetTotalValence() != (1 if a.GetAtomicNum() == 1 else 4) for a in m.GetAtoms()):
        raise ValueError("Expected a neutral closed-shell hydrocarbon")
    if any(b.GetBondType() not in (Chem.BondType.SINGLE, Chem.BondType.DOUBLE,
                                   Chem.BondType.TRIPLE) for b in m.GetBonds()):
        raise ValueError("Expected localized single, double or triple bonds")
    axis = m.GetBondWithIdx(bond_index)
    if axis.GetBondType() != Chem.BondType.DOUBLE or focus not in (
            axis.GetBeginAtomIdx(), axis.GetEndAtomIdx()):
        raise ValueError("Choose a double bond and one of its ends")
    for end in (axis.GetBeginAtom(), axis.GetEndAtom()):
        if end.GetDegree() != 3:
            raise ValueError("Expected an ordinary alkene with two exterior carriers at each end")
    ports = tuple(b.GetOtherAtomIdx(focus) for b in m.GetAtomWithIdx(focus).GetBonds()
                  if b.GetIdx() != bond_index)
    for depth in range(1, max_depth + 1):
        probe, full = _probe(m, focus, ports, depth, max_atoms)
        root = probe.GetAtomWithIdx(0)
        root.SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CW)
        rdCIPLabeler.AssignCIPLabels(probe, atomsToLabel=[0])
        if root.HasProp("_CIPCode"):
            hand = root.GetProp("_CIPCode")
            if hand not in ("R", "S"):
                raise ValueError(f"Unexpected reporter descriptor {hand}")
            senior = ports[0 if hand == "R" else 1]
            return Result("strict", ports, depth, senior, hand, Chem.MolToSmiles(probe))
        if full:
            return Result("rule_1a_tie", ports, depth)
    return Result("depth_limit", ports, max_depth)


def from_smiles(smiles):
    params = Chem.SmilesParserParams()
    params.removeHs = False
    params.parseName = False
    return Chem.MolFromSmiles(smiles, params)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    parser.add_argument("--bond", required=True, type=int)
    parser.add_argument("--end", required=True, type=int)
    parser.add_argument("--max-depth", type=int, default=32)
    parser.add_argument("--max-atoms", type=int, default=100_000)
    args = parser.parse_args()
    try:
        result = compare(from_smiles(args.smiles), args.bond, args.end,
                         max_depth=args.max_depth, max_atoms=args.max_atoms)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(asdict(result), indent=2))
