"""Compare each isotope position with its predicted senior ports and first unequal spheres."""

import argparse
import csv
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from check_alkene_axis_actions import family, framed
from polycyclic_alkene_priority import read


def predictions(ring, n, kind):
    """Each row is atom, forward interval, senior port numbers, deciding spheres."""
    length = n + 2
    for j, atom in enumerate(ring.ports):
        yield atom, (j - 1) % 4, {j: 1, (j - 1) % 4: length + 1}
    # In the generator each directed interval is a contiguous block. The
    # hydrocarbon's terminal array entry is the methyl attached at position 1.
    block_size = length - 1 + (kind == "hydrocarbon")
    for j in range(4):
        for offset in range(block_size):
            atom = 6 + j * block_size + offset
            methyl = offset == length - 1
            along = 1 if methyl else offset + 1
            yield atom, j, {j: 1 + along + methyl, (j + 1) % 4: 1 + length - along + methyl}


def rows():
    for n in (1, 2, 4, 8):
        for kind in ("ether", "hydrocarbon"):
            ring = family(n, kind, label=0)
            for opposite in (False, True):
                fixed = framed(ring, opposite)
                visited = set()
                for atom, j, expected in predictions(ring, n, kind):
                    assert atom not in visited
                    visited.add(atom)
                    mol = Chem.Mol(fixed.mol)
                    site = mol.GetAtomWithIdx(atom)
                    isotope = {6: 13, 8: 18}[site.GetAtomicNum()]
                    site.SetIsotope(isotope)
                    focus = mol.GetBondBetweenAtoms(*ring.axis)
                    result = read(mol, bond_index=focus.GetIdx())
                    assert tuple(end.atom for end in result.ends) == ring.axis
                    for end in result.ends:
                        port, = (p for p in expected if p % 2 == ring.axis.index(end.atom))
                        assert (end.senior, end.rule, end.sphere) == (
                            ring.ports[port], "Centres-2", expected[port]
                        ), (n, kind, atom, j, end)
                    rdCIPLabeler.AssignCIPLabels(mol, bondsToLabel=[focus.GetIdx()])
                    letter = "E" if opposite ^ bool(j % 2) else "Z"
                    assert result.descriptor == focus.GetProp("_CIPCode") == letter
                    yield (n, kind, "opposite" if opposite else "same", atom, isotope, j,
                           (j + 1) % 4, result.ends[0].sphere, result.ends[1].sphere, letter)
                assert visited == set(range(ring.mol.GetNumAtoms())) - set(ring.axis)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, required=True)
    args = parser.parse_args()
    with args.export.open("w", newline="") as out:
        table = csv.writer(out, delimiter="\t", lineterminator="\n")
        table.writerow(("n", "rim", "P0_P1", "tracer_atom_0based", "tracer_mass",
                        "senior_segment_start", "senior_segment_end",
                        "first_sphere_X", "first_sphere_Y", "derivative_CIP"))
        count = 0
        for row in rows():
            table.writerow(row)
            count += 1
    print(f"{count} isotope placements and geometries matched both endpoint predictions and RDKit CIP")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
