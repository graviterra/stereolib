"""Construct a localized hydrocarbon with specified alkene end-history effects.

Each site is a ring C=C followed by the requested number of saturated carbons.
Marks 0, L, R and B place a copied acyclic ligand on neither, the first, the
second, or both ends in cyclic order. At a marked end the independently rooted
Rule 1a comparison selects the ring arm; starting with the partner visited
selects the pendant. At unmarked ends carbon beats hydrogen in sphere I.
The output is a V3000 connection table. Pairing C/T requests the two ring
arms on the same/opposite side; an omitted pairing leaves geometry unspecified.
Templates that sanitize to aromatic bonds are outside the localized model.
"""
import argparse
from dataclasses import dataclass
from pathlib import Path

from rdkit import Chem


@dataclass(frozen=True)
class Layout:
    size: int
    axes: tuple[tuple[int, int], ...]
    exterior: dict[int, int]


def layout(spacers, marks):
    if not spacers or any(type(s) is not int or s < 0 for s in spacers):
        raise ValueError("give one nonnegative spacer length per axis")
    if len(spacers) != len(marks) or any(c not in ("0", "L", "R", "B") for c in marks):
        raise ValueError("give one mark (0, L, R or B) per axis")
    axes = []
    exterior = {}
    size = sum(spacers) + 2 * len(spacers)
    if size < 3:
        raise ValueError("a simple molecular ring requires at least three atoms")
    p = 0
    for gap, mark in zip(spacers, marks, strict=True):
        axes.append((p, p+1))
        if mark in ("L", "B"):
            exterior[p] = (p-1) % size
        if mark in ("R", "B"):
            exterior[p+1] = (p+2) % size
        p += 2 + gap
    return Layout(size, tuple(axes), exterior)


def build(spacers, marks, *, pairing=None, reverse=None, max_atoms=100_000):
    spec = layout(spacers, marks)
    n = spec.size
    if type(max_atoms) is not int or max_atoms < n:
        raise ValueError("ring exceeds atom budget")
    if pairing is not None and (len(pairing) != len(marks) or any(c not in ("C", "T") for c in pairing)):
        raise ValueError("give one C or T ring pairing per axis")
    if pairing is not None and n < 8:
        raise ValueError("explicit ring E/Z fixtures require a ring of at least eight atoms")
    if reverse is None:
        reverse = "0" * len(marks)
    if len(reverse) != len(marks) or any(c not in ("0", "1") for c in reverse):
        raise ValueError("give one 0/1 bond-order reversal per axis")
    mol = Chem.RWMol()
    for _ in range(n):
        mol.AddAtom(Chem.Atom(6))
    starts = {p: (bit == "1") for (p, _), bit in zip(spec.axes, reverse, strict=True)}
    for i in range(n):
        j = (i+1) % n
        if i in starts:
            u, v = (j, i) if starts[i] else (i, j)
            mol.AddBond(u, v, Chem.BondType.DOUBLE)
        else:
            mol.AddBond(i, j, Chem.BondType.SINGLE)

    # A state carries the previous and current *template* sites. Continuing
    # around the circle and taking a copy of an external arm are distinct
    # transitions even when they reach the same template site.
    for root, first in spec.exterior.items():
        pending = [(root, root, first, 1, True, Chem.BondType.SINGLE)]
        while pending:
            parent, previous, site, depth, spine, order = pending.pop()
            if mol.GetNumAtoms() >= max_atoms:
                raise ValueError("copied ligands exceed atom budget")
            atom = mol.AddAtom(Chem.Atom(6))
            mol.AddBond(parent, atom, order)
            if depth == n or (spine and depth == n-1):
                continue
            forward = (2 * site - previous) % n
            bond = mol.GetBondBetweenAtoms(site, forward).GetBondType()
            pending.append((atom, site, forward, depth+1, spine, bond))
            if site in spec.exterior:
                pending.append((atom, site, spec.exterior[site], depth+1, False, Chem.BondType.SINGLE))
    Chem.SanitizeMol(mol)
    if any(b.GetIsAromatic() for b in mol.GetBonds()):
        raise ValueError("aromatic perception removes the specified localized axes")
    if pairing is not None:
        for (p, q), letter, bit in zip(spec.axes, pairing, reverse, strict=True):
            bond = mol.GetBondBetweenAtoms(p, q)
            refs = ((p-1) % n, (q+1) % n)
            bond.SetStereoAtoms(*(refs[::-1] if bit == "1" else refs))
            bond.SetStereo(Chem.BondStereo.STEREOCIS if letter == "C" else Chem.BondStereo.STEREOTRANS)
        Chem.SetDoubleBondNeighborDirections(mol)
    return mol.GetMol(), spec


def v3000_record(mol, spec, pairing=None):
    """Write the specified ring frames and retain unassigned pendant geometry."""
    ring_axes = {tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in mol.GetBonds()
                 if b.IsInRing() and b.GetBondType() == Chem.BondType.DOUBLE}
    rings = mol.GetRingInfo().AtomRings()
    if (len(rings) != 1 or set(rings[0]) != set(range(spec.size))
            or len(spec.axes) != len(ring_axes) or set(spec.axes) != ring_axes):
        raise ValueError("ring specification does not match the registered molecule")
    if pairing is not None and (len(pairing) != len(spec.axes)
                                or any(c not in ("C", "T") for c in pairing)):
        raise ValueError("give one C or T ring pairing per axis")
    source = Chem.Mol(mol)
    for bond in source.GetBonds():
        if bond.GetBondType() == Chem.BondType.DOUBLE and bond.GetStereo() == Chem.BondStereo.STEREONONE:
            bond.SetStereo(Chem.BondStereo.STEREOANY)
    block = Chem.MolToV3KMolBlock(source)
    back = Chem.MolFromMolBlock(block)
    if back is None or (back.GetNumAtoms(), back.GetNumBonds()) != (mol.GetNumAtoms(), mol.GetNumBonds()):
        raise ValueError("V3000 readback lost the molecular graph")
    expected = dict(zip(spec.axes, pairing, strict=True)) if pairing is not None else {}
    for atom in back.GetAtoms():
        if (atom.GetAtomicNum() != 6 or atom.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
                or atom.GetIsotope() or atom.GetFormalCharge() or atom.GetNumRadicalElectrons()):
            raise ValueError("V3000 readback changed a carbon atom or assigned tetrahedral stereo")
    for bond in mol.GetBonds():
        a, b = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        restored = back.GetBondBetweenAtoms(a, b)
        if restored is None or restored.GetBondType() != bond.GetBondType():
            raise ValueError("V3000 readback changed a registered bond")
        if bond.GetBondType() != Chem.BondType.DOUBLE:
            continue
        ends = tuple(sorted((a, b)))
        letter = expected.get(ends)
        stereo = restored.GetStereo()
        if stereo in (Chem.BondStereo.STEREOANY, Chem.BondStereo.STEREONONE):
            if letter is not None:
                raise ValueError(f"V3000 readback lost ring geometry at bond {ends}")
            continue
        if letter is None or stereo not in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ,
                                             Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE):
            raise ValueError(f"V3000 readback introduced unexpected geometry at bond {ends}")
        u, v = ends
        refs = tuple(restored.GetStereoAtoms())
        if restored.GetBeginAtomIdx() != u:
            refs = refs[::-1]
        opposite = stereo in (Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)
        ring_trans = opposite ^ (refs[0] != (u-1) % spec.size) ^ (refs[1] != (v+1) % spec.size)
        if ring_trans != (letter == "T"):
            raise ValueError(f"V3000 readback inverted ring geometry at bond {ends}")
    return block + "$$$$\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("marks")
    parser.add_argument("spacers", nargs="+", type=int)
    parser.add_argument("--pairing")
    parser.add_argument("--reverse")
    parser.add_argument("--max-atoms", type=int, default=100_000)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    try:
        mol, spec = build(args.spacers, args.marks, pairing=args.pairing, reverse=args.reverse,
                       max_atoms=args.max_atoms)
        block = v3000_record(mol, spec, args.pairing)
        if args.out:
            args.out.write_text(block)
        else:
            print(block, end="")
    except (ValueError, RuntimeError, OSError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    main()
