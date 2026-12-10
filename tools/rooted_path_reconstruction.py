"""Recover the selected port component from one origin-marked simple path.

Start with a fresh carbon root and one singly bonded heavy port. Delete the
root, take the port's component, and restore the root and all its bonds into
that component. A certificate numbers heavy vertices by depth along one
real occurrence path starting with the root and port. It records the element,
ordinary hydrogen children, ordinary heavy children, and the ancestor depth
of every immediate ring-return child at each non-root vertex. Isotopes and
stereochemistry are ignored. This observation is richer than a CIP ranking.
"""
import argparse
import json
import sys

from rdkit import Chem

from alkene_rule1a_reporter import SOURCE_VALENCE, _expanded, from_smiles

VALENCE = {**SOURCE_VALENCE, 9: 1, 17: 1, 35: 1, 53: 1}


def observe_spine(mol, path):
    """Project the path in the H-expanded molecule. Only the root's selected port is read."""
    m = _expanded(mol)
    path = tuple(path)
    if (len(path) < 2 or any(type(i) is not int or not 0 <= i < m.GetNumAtoms() for i in path)
            or len(set(path)) != len(path)):
        raise ValueError("Expected a simple physical path starting with root and port")
    root = m.GetAtomWithIdx(path[0])
    if (root.GetAtomicNum() != 6 or root.GetTotalValence() != 4 or root.GetFormalCharge()
            or root.GetNumRadicalElectrons() or root.HasQuery() or root.GetIsAromatic()):
        raise ValueError("Expected a fresh neutral nonaromatic carbon root")

    rows = []
    earlier = {path[0]: 0}
    for depth, (prev, here) in enumerate(zip(path, path[1:]), 1):
        atom = m.GetAtomWithIdx(here)
        z = atom.GetAtomicNum()
        if (z == 1 or z not in VALENCE or atom.GetDegree() != VALENCE[z]
                or atom.GetFormalCharge() or atom.GetNumRadicalElectrons()
                or atom.HasQuery() or atom.GetIsAromatic()):
            raise ValueError("Expected a neutral saturated C/N/O/halogen spine atom")
        if m.GetBondBetweenAtoms(prev, here) is None:
            raise ValueError("Successive physical indices must be bonded")
        hydrogens = 0
        forward = 0
        returns = []
        for bond in atom.GetBonds():
            if bond.HasQuery() or bond.GetBondType() != Chem.BondType.SINGLE:
                raise ValueError("All bonds in the selected component must be ordinary and single")
            other = bond.GetOtherAtom(atom)
            idx = other.GetIdx()
            if idx == prev:
                continue
            if idx in earlier:
                returns.append(earlier[idx])
            elif other.GetAtomicNum() == 1:
                if (other.GetDegree() != 1 or other.GetFormalCharge()
                        or other.GetNumRadicalElectrons() or other.HasQuery()):
                    raise ValueError("Expected terminal neutral hydrogens")
                hydrogens += 1
            else:
                forward += 1
        rows.append(dict(z=z, hydrogens=hydrogens, forward=forward, returns=sorted(returns)))
        earlier[here] = depth
    return rows


def reconstruct(rows):
    """Check path rows and return the rooted constitution, indexed by spine depth.

    Each earlier non-parent neighbour gives one chord, recorded at its later end.
    At a non-root position, every later neighbour uses one ordinary heavy child.
    If they exhaust its forward count, no non-root vertex has an unseen neighbour.
    Connectivity after deleting the root now certifies coverage of the component.
    A port has depth 1. Root hydrogens and exterior branches are outside the read.
    """
    if not isinstance(rows, list) or not rows:
        raise ValueError("Expected a nonempty list of non-root spine rows")
    elements = [6]
    hydrogens = [None]
    edges = []
    used_forward = [0] * (1 + len(rows))
    for depth, row in enumerate(rows, 1):
        if not isinstance(row, dict) or set(row) != {"z", "hydrogens", "forward", "returns"}:
            raise ValueError("Expected z, hydrogens, forward and returns in each row")
        z, h, forward = row["z"], row["hydrogens"], row["forward"]
        if any(type(i) is not int or i < 0 for i in (z, h, forward)):
            raise ValueError("Element and child counts must be nonnegative integers")
        targets = row["returns"]
        if (not isinstance(targets, list)
                or any(type(i) is not int or not 0 <= i < depth - 1 for i in targets)
                or len(set(targets)) != len(targets)):
            raise ValueError("Return targets must be distinct non-parent ancestor depths")
        if z == 1 or z not in VALENCE or 1 + h + forward + len(targets) != VALENCE[z]:
            raise ValueError("Inconsistent single-bond saturation at a spine vertex")
        elements.append(z)
        hydrogens.append(h)
        for earlier in [depth - 1, *targets]:
            edges.append((earlier, depth))
            used_forward[earlier] += 1

    if used_forward[0] > VALENCE[6]:
        raise ValueError("Too many selected attachments at the carbon root")
    if any(row["forward"] != used_forward[i] for i, row in enumerate(rows, 1)):
        raise ValueError("Heavy children are not exhausted exactly by the reconstructed edges")
    return dict(elements=elements, hydrogens=hydrogens, edges=sorted(edges), root=0, port=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_subparsers(dest="mode", required=True)
    observe = mode.add_parser("observe", help="emit certified rows for a supplied physical path")
    observe.add_argument("smiles")
    observe.add_argument("--path", type=int, nargs="+", required=True,
                         help="physical heavy atom indices, starting with root and port")
    decode = mode.add_parser("decode", help="read path rows and reconstruct the selected graph")
    decode.add_argument("file", type=argparse.FileType("r"), nargs="?", default=sys.stdin)
    args = parser.parse_args()
    try:
        if args.mode == "observe":
            result = observe_spine(from_smiles(args.smiles), args.path)
            reconstruct(result)
        else:
            result = reconstruct(json.load(args.file))
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
