"""Check short cyclic aldohexopyranose networks against RDKit's whole-graph labels.

Enumerate every cycle of two, three or four numbered residues with inverse
linkages allowed, every combination of acceptor slots, and all compatible
patterns of C2 acetamido groups on the cycle. Add one donor at each remaining
permitted hydroxyl of every cycle residue. Sample one reproducible epimer
assignment and shuffle the atom and linkage orders for each of the 2,793 cases.
"""

from collections import Counter
from itertools import product
from random import Random

from check_glucopyranose_tree_cip import network_descriptors, network_molecule
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

SLOTS = (2, 3, 4, 6)


def check_context(slots, acetyl, rng):
    n = len(slots)
    edges = [(i, (i + 1) % n, slot) for i, slot in enumerate(slots)]
    size = n
    for parent in range(n):
        already_used = slots[(parent - 1) % n]
        for slot in SLOTS:
            if slot != already_used and not (slot == 2 and parent in acetyl):
                edges.append((size, parent, slot))
                size += 1

    flips = {
        (residue, j) for residue in range(size) for j in range(1, 6) if rng.randrange(2)
    }
    rng.shuffle(edges)
    mol, indices = network_molecule(size, edges, flips, acetyl)
    for atom in mol.GetAtoms():
        if atom.HasProp("_CIPCode"):
            atom.ClearProp("_CIPCode")
    order = list(range(mol.GetNumAtoms()))
    rng.shuffle(order)
    new_id = {old: i for i, old in enumerate(order)}
    mol = Chem.RenumberAtoms(mol, order)
    rdCIPLabeler.AssignCIPLabels(mol)
    measured = [
        "".join(
            mol.GetAtomWithIdx(new_id[indices[r, 6 - j]]).GetProp("_CIPCode")
            for j in range(1, 6)
        )
        for r in range(size)
    ]
    assert measured == network_descriptors(size, edges, flips, acetyl), (
        slots,
        acetyl,
        edges,
    )


def main():
    rng = Random(78991)
    counts = Counter()
    for n in (2, 3, 4):
        for slots in product(SLOTS, repeat=n):
            eligible = [i for i in range(n) if slots[(i - 1) % n] != 2]
            for bits in product((0, 1), repeat=len(eligible)):
                acetyl = {i for i, bit in zip(eligible, bits, strict=True) if bit}
                check_context(slots, acetyl, rng)
                counts[n] += 1
    # One possible C2 state for linkage to O2 and two for each other slot.
    assert counts == {2: 7**2, 3: 7**3, 4: 7**4}
    print(
        f"{sum(counts.values())} mixed cyclic networks, including {counts[2]} reciprocal contexts; every labelled carbon matched."
    )


if __name__ == "__main__":
    main()
