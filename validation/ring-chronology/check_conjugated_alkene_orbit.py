"""Replay inequivalent RDKit CIP labels on equivalent conjugated bonds in one ring.

The eight-membered ring has two identical unsaturated pendants. All four
double-bond frames are specified. The independent Rule 1a trace below uses
the hydrogen-complete occurrence tree and retains parent-grouped rows.
"""

import sys
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors

from check_alkene_bond_order_cube import identity, labels
from check_alkene_orbit_labels import reverse_v3000, verify_map

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import retained_tree
from polycyclic_alkene_priority import _graph
from unicyclic_constitutional_priority import _combine


SINGLE, DOUBLE = Chem.BondType.SINGLE, Chem.BondType.DOUBLE
CIS, TRANS = Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS
# Each quadruple is (substituted end, CH end, carrier on first end, carrier on second).
AXES = [(0, 1, 7, 2), (3, 2, 4, 1), (12, 13, 11, 14), (21, 22, 20, 23)]
EXCHANGE = [(3 - i) % 8 for i in range(8)] + list(range(17, 26)) + list(range(8, 17))
ACTION = [1, 0, 3, 2]


def molecule():
    mol = Chem.RWMol()
    for _ in range(26):
        mol.AddAtom(Chem.Atom("C"))
    for i in range(8):
        if i not in (0, 2):
            mol.AddBond(i, (i + 1) % 8, SINGLE)
    for root, start in [(0, 8), (3, 17)]:
        # Four methylenes, then C(=CH-CH3)-CH2-CH3.
        mol.AddBond(root, start, SINGLE)
        for i in range(start, start + 4):
            mol.AddBond(i, i + 1, SINGLE)
        for u, v in [(5, 6), (4, 7), (7, 8)]:
            mol.AddBond(start + u, start + v, SINGLE)
    for p, q, _, _ in AXES:
        mol.AddBond(p, q, DOUBLE)
    Chem.SanitizeMol(mol)
    for p, q, a, b in AXES:
        axis = mol.GetBondBetweenAtoms(p, q)
        axis.SetStereoAtoms(a, b)
        axis.SetStereo(CIS)
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol


def verify_frames(mol, axes, permutation):
    assert mol.GetRingInfo().NumRings() == 1
    assert sum(b.GetBondType() == DOUBLE for b in mol.GetBonds()) == len(axes)
    bits, stored = [], []
    for i, (p, q, a, b) in enumerate(axes):
        axis = mol.GetBondBetweenAtoms(p, q)
        assert axis.GetBondType() == DOUBLE and axis.IsInRingSize(8) == (i < 2)
        reverse = axis.GetBeginAtomIdx() == q
        refs = tuple(axis.GetStereoAtoms())
        lref, rref = refs[::-1] if reverse else refs
        assert mol.GetBondBetweenAtoms(p, lref) and mol.GetBondBetweenAtoms(q, rref)
        tag = axis.GetStereo()
        assert tag in (CIS, TRANS, Chem.BondStereo.STEREOZ, Chem.BondStereo.STEREOE)
        trans = tag in (TRANS, Chem.BondStereo.STEREOE)
        bits.append(trans ^ (lref != a) ^ (rref != b))
        stored.append(reverse)
    assert not any(bits), bits
    verify_map(mol, axes, permutation, ACTION, bits)
    return tuple(stored)


def arm_rows(atoms, tree, real, z, parent, current, remaining):
    label = z[atoms[current]]
    if remaining == 1:
        return ((label,),)
    if not real[current]:
        return ((label,), (0, 0, 0))
    return _combine(label, [
        arm_rows(atoms, tree, real, z, current, nxt, remaining - 1)
        for nxt in tree[current] if nxt != parent
    ])


def check_spheres(mol):
    _, z, adj, extra = _graph(mol)
    for (p, q, ring, _), pendant in zip(AXES[:2], (8, 17), strict=True):
        for entered in (False, True):
            root = q if entered else p
            atoms, tree, real, *_ = retained_tree(
                root, z, adj, extra, [0] * len(z), {}, 1000, ValueError
            )
            focus = next(i for i in tree[0] if real[i] and atoms[i] == p) if entered else 0
            starts = [next(i for i in tree[focus] if atoms[i] == v and real[i]) for v in (ring, pendant)]
            left, right = [arm_rows(atoms, tree, real, z, focus, i, 8) for i in starts]
            assert left[:7] == right[:7] and len(left) == len(right) == 8
            partner_children = (0, 0, 0) if entered else (6, 6, 1)
            assert left[7] == (*partner_children, 0, 0, 0, 6, 1, 1)
            assert right[7] == (1, 1, 1, 0, 0, 0, 1, 1, 1)
            print(f"Atom {p}, {'entered' if entered else 'fresh'}: tie I–VII, VIII "
                  f"ring {left[7]} vs pendant {right[7]}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    if rdBase.rdkitVersion not in ("2025.09.6", "2026.09.3"):
        raise SystemExit(f"Expected RDKit 2025.09.6 or 2026.09.3, found {rdBase.rdkitVersion}")
    original = molecule()
    reference = identity(original)
    block = Chem.MolToV3KMolBlock(original)
    print(f"RDKit {rdBase.rdkitVersion}, {rdMolDescriptors.CalcMolFormula(original)}")
    print("Atom-exchange permutation (zero-based):", *EXCHANGE)
    check_spheres(original)
    for mask in product((0, 1), repeat=2):
        mol = reverse_v3000(block, AXES[:2], mask)
        assert identity(mol) == reference
        assert verify_frames(mol, AXES, EXCHANGE) == (*mask, False, False)
        word = labels(mol, AXES)
        assert word == "".join("E" if bit else "Z" for bit in mask) + "ZZ"
        print(f"Mask {mask}: {word} (two ring, two pendant)")

    canonical = Chem.MolFromSmiles(reference[0])
    assert canonical is not None and identity(canonical) == reference
    mapping = canonical.GetSubstructMatch(original, useChirality=True)
    assert len(mapping) == original.GetNumAtoms()
    axes = [tuple(mapping[i] for i in axis) for axis in AXES]
    exchange = [0] * len(mapping)
    for i, j in enumerate(mapping):
        exchange[j] = mapping[EXCHANGE[i]]
    verify_frames(canonical, axes, exchange)
    axes.sort(key=lambda a: canonical.GetBondBetweenAtoms(*a[:2]).GetIdx())
    read = labels(canonical, axes)
    ring, pendant = [], []
    for axis, ch in zip(axes, read, strict=True):
        (ring if canonical.GetBondBetweenAtoms(*axis[:2]).IsInRing() else pendant).append(ch)
    assert sorted(ring) == ["E", "Z"] and pendant == ["Z", "Z"]
    print(f"Canonical reread: {reference[0]}, {Chem.MolToInchiKey(canonical)}, "
          f"ring labels {''.join(ring)}, pendant labels {''.join(pendant)}")


if __name__ == "__main__":
    main()
