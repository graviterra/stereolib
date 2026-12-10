"""Test whether a carbon-rooted cactus exchanges two bonded atoms, ignoring stereo and isotopes.

Atom indices refer to the H-expanded molecule. Delete the root, retain the components
containing the two ports, then restore the root and every edge to those components.
All retained bonds must be single and all retained atoms must satisfy the neutral
closed-shell valences listed below. Each cyclic block must be a simple cycle; spiro junctions are allowed.
"""
import argparse
import json

from rdkit import Chem

from polycyclic_alkene_priority import _blocks

# A terminal real occurrence has a monovalent element. Every element that can
# lie on a cycle always has at least two neighbours in the admitted model.
VALENCES = {1: {1}, 5: {3}, 6: {4}, 7: {3}, 8: {2}, 9: {1},
            14: {4}, 15: {3, 5}, 16: {2, 4, 6}, 17: {1}, 35: {1}, 53: {1}}


def _rooted_blocks(adj):
    """Orient the block-cut tree from atom 0; list each cyclic block in walking order."""
    blocks = {}
    incident = [[] for _ in adj]
    for (u, v), block in _blocks(adj).items():
        if u >= v:
            continue
        neighbors = blocks.setdefault(block, {})
        neighbors.setdefault(u, []).append(v)
        neighbors.setdefault(v, []).append(u)
    for block, neighbors in blocks.items():
        if len(neighbors) != 2 and any(len(ns) != 2 for ns in neighbors.values()):
            return None
        for atom in neighbors:
            incident[atom].append(block)

    entering = [None] * len(adj)
    outward = [[] for _ in adj]
    order = [0]
    for anchor in order:
        for block in incident[anchor]:
            if block == entering[anchor]:
                continue
            neighbors = blocks[block]
            child = neighbors[anchor][0]
            children = [child]
            if len(neighbors) > 2:
                previous = anchor
                while True:
                    a, b = neighbors[child]
                    previous, child = child, b if a == previous else a
                    if child == anchor:
                        break
                    children.append(child)
            for child in children:
                entering[child] = block
            order.extend(children)
            outward[anchor].append(children)
    return order, outward


def _root_key(elements, order, outward, mark, types):
    """Intern comparable rooted types; both markings must use the same table."""
    keys = [0] * len(elements)
    for atom in reversed(order):
        branches = []
        for children in outward[atom]:
            word = tuple(keys[child] for child in children)
            # A cycle at a fixed anchor admits both directions; a bridge has one child.
            branches.append(min(word, word[::-1]))
        key = (elements[atom], atom == mark, tuple(sorted(branches)))
        keys[atom] = types.setdefault(key, len(types) + 1)
    return keys[0]


def _cactus_exchange_expanded(mol, focus, ports):
    """As cactus_exchange, with an already H-expanded molecule."""
    # Imported here so the reporter can call this fast path on its own expanded input.
    from alkene_rule1a_reporter import _carrier_atoms

    try:
        ports = tuple(ports)
        selected = _carrier_atoms(mol, focus, ports)
    except (TypeError, ValueError):
        return None
    # Index zero is the root expected by the iterative block decomposition.
    atoms = [focus, *sorted(selected - {focus})]
    local = {physical: idx for idx, physical in enumerate(atoms)}
    adj = []
    elements = []
    for physical in atoms:
        atom = mol.GetAtomWithIdx(physical)
        if (atom.HasQuery() or atom.GetIsAromatic() or atom.GetFormalCharge()
                or atom.GetNumRadicalElectrons()
                or atom.GetTotalValence() not in VALENCES.get(atom.GetAtomicNum(), ())):
            return None
        elements.append(atom.GetAtomicNum())
        neighbors = []
        for bond in atom.GetBonds():
            other = bond.GetOtherAtomIdx(physical)
            if other in local:
                if bond.HasQuery() or bond.GetBondType() != Chem.BondType.SINGLE:
                    return None
                neighbors.append(local[other])
        adj.append(neighbors)
    rooted = _rooted_blocks(adj)
    if rooted is None:
        return None
    types = {}
    left, right = (_root_key(elements, *rooted, local[port], types) for port in ports)
    return left == right


def cactus_exchange(mol, focus, ports) -> bool | None:
    """Return a root-fixed constitutional exchange verdict, or None outside the domain.

    Equality of the two marked rooted graph types is equivalent to an automorphism
    carrying the first port to the second. Every vertex and block is visited a
    bounded number of times; the initial reindexing sorts the selected atom indices.
    """
    from alkene_rule1a_reporter import _expanded

    try:
        expanded = _expanded(mol)
    except (TypeError, ValueError):
        return None
    return _cactus_exchange_expanded(expanded, focus, ports)


if __name__ == "__main__":
    from alkene_rule1a_reporter import from_smiles

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    parser.add_argument("--end", type=int, required=True, help="fresh carbon root")
    parser.add_argument("--ports", nargs=2, type=int, required=True, metavar=("A", "B"))
    args = parser.parse_args()
    print(json.dumps({"exchange": cactus_exchange(from_smiles(args.smiles), args.end, args.ports)}))
