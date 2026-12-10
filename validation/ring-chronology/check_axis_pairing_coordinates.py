"""Replay the four-ray pairing and Standard InChI from each saved 3D cage."""

import argparse
import csv
from pathlib import Path

from rdkit.Chem import rdinchi

from check_alkene_auxiliaries import dot, pairing


def coordinate_data(block):
    """Read exact V2000 coordinates and remove the sole isotope on the first hub."""
    lines = block.splitlines()
    assert "3D" in lines[1] and lines[3].endswith("V2000")
    atoms, bonds = int(lines[3][:3]), int(lines[3][3:6])
    coordinates = []
    for line in lines[4 : 4 + atoms]:
        assert int(line[34:36]) == 0 and int(line[39:42]) == 0, "Unexpected mass offset or atom parity"
        point = []
        for start in (0, 10, 20):
            whole, fraction = line[start : start + 10].strip().split(".")
            assert len(fraction) == 4
            point.append(int(whole + fraction))
        coordinates.append(point)

    first_bond = 4 + atoms
    first_property = first_bond + bonds
    assert all(int(line[9:12]) == 0 for line in lines[first_bond:first_property]), "Unexpected bond stereo"
    assert lines[4][31:34].strip() == "C"
    assert [line.split() for line in lines[first_property:]] == [
        ["M", "ISO", "1", "1", "13"], ["M", "END"],
    ], "Expected a single carbon-13 label on the first hub"
    parent_block = "\n".join(lines[:first_property] + ["M  END"]) + "\n"
    return coordinates, parent_block


def delta(points, i, j):
    return tuple(b - a for a, b in zip(points[i], points[j], strict=True))


def read_geometry(points):
    # Hubs X,Y are atoms 0,1. Ports P0,P1,P2,P3 are atoms 2,3,4,5.
    axis = delta(points, 0, 1)
    left = delta(points, 4, 2)
    right = delta(points, 5, 3)
    determinant = dot(axis, axis) * dot(left, right) - dot(axis, left) * dot(axis, right)
    # Require the signs of all four projected ray pairs to agree as well.
    cis = pairing(points, 0, 1, 2, 4, 3, 5)
    assert determinant and (determinant > 0) == cis
    return cis, determinant


def identifiers(block):
    value, status, message, _, _ = rdinchi.MolBlockToInchi(block)
    assert status == 0 and value.startswith("InChI=1S/"), message
    return value, rdinchi.InchiToInchiKey(value)


def main(folder):
    with (folder / "coordinate-checks.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    reference = {(row["hub"], row["P0_P1"]): row for row in rows}
    assert len(reference) == len(rows) == 4
    observed = {"C": set(), "13C": set()}
    determinants = []
    for label in ("cis", "trans"):
        block = (folder / f"hub-13C-{label}.mol").read_text()
        points, parent_block = coordinate_data(block)
        cis, determinant = read_geometry(points)
        assert cis == (label == "cis")
        determinants.append(determinant)
        for hub, source in (("13C", block), ("C", parent_block)):
            row = reference[hub, label]
            assert (row["kind"], row["n"]) == ("ether", "8")
            value, key = identifiers(source)
            assert (value, key) == (row["standard_inchi"], row["inchikey"]), (hub, label, key)
            observed[hub].add(value)
            print(label, hub, determinant, key, sep="\t")
    assert determinants[0] == -determinants[1]
    assert len(observed["C"]) == 1 and len(observed["13C"]) == 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    main(parser.parse_args().folder)
