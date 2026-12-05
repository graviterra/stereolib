"""Isolate 3D donor perception from CIP ranking on the frozen dependent-hub ring panel."""
import csv
import itertools
import json
from collections import Counter
from pathlib import Path
import sys

from rdkit import Chem, __version__ as rdkit_version

from check_alkene_auxiliaries import pairing
from check_alkene_donors import PANELS, volume_labels
from check_bond_orientation import neighbors, prepared, read


HUBS = (7, 8)
DONORS = (*HUBS, 9, 13, 17, 21)
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def volume(points, atoms):
    a, b, c, d = [points[i] for i in atoms]
    u, v, w = [[x-y for x, y in zip(t, d, strict=True)] for t in (a, b, c)]
    return sum(u[i]*(v[(i+1) % 3]*w[(i+2) % 3] - v[(i+2) % 3]*w[(i+1) % 3]) for i in range(3))


def minors(points, hub, rays):
    return [volume(points, [hub if i == j else v for i, v in enumerate(rays)]) for j in range(4)]


def xyz(points, mirror):
    return [[-x if mirror else x, y, z] for x, y, z in points]


def centroid_numerators(points, ns):
    # Denominator is 40000 Angstrom^-1. Keep the rational centroids exact.
    out = [[4*v for v in point] for point in points]
    for hub in HUBS:
        out[hub] = [sum(points[i][j] for i in ns[hub]) for j in range(3)]
    return out


def measured(mol, points, units, ns, tags):
    m = Chem.Mol(mol)
    for i, pt in enumerate(points):
        m.GetConformer().SetAtomPosition(i, [v/units for v in pt])
    Chem.AssignStereochemistryFrom3D(m)
    for i in tags:
        v = volume(points, ns[i])
        if v == 0:
            raise ValueError("flat four-ligand control")
        m.GetAtomWithIdx(i).SetChiralTag(CW if v < 0 else CCW)
    bond = m.GetBondBetweenAtoms(0, 1)
    bond.SetStereoAtoms(7, 2)
    cis = pairing(points, 0, 1, 7, 8, 2, 5)
    bond.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    m.RemoveAllConformers()
    return read(m, 0, 1)[0]


def check_orders(case, ns, hub):
    """Read the actual RDKit tag in all 24 written orders, in a common parity frame."""
    points = case["points"]
    bonds = list(case["bonds"])
    slots = [i for i, (a, b, _) in enumerate(bonds) if hub in (a, b)]
    rays = ns[hub]
    seen = set()
    for perm in itertools.permutations(range(4)):
        reordered = bonds.copy()
        for slot, source in zip(slots, perm, strict=True):
            reordered[slot] = bonds[slots[source]]
        m = prepared(dict(case, bonds=reordered), False)
        actual = [a.GetIdx() for a in m.GetAtomWithIdx(hub).GetNeighbors()]
        if actual != [rays[i] for i in perm]:
            raise ValueError("parser changed the test order")
        Chem.AssignAtomChiralTagsFromStructure(m)
        first = volume(points, [*actual[:3], hub])
        fallback = volume(points, [actual[0], actual[1], hub, actual[3]])
        threshold = 10000**3 // 10
        value = first if abs(first) > threshold else fallback
        expected = (CW if value < 0 else CCW) if abs(value) > threshold else Chem.ChiralType.CHI_UNSPECIFIED
        if m.GetAtomWithIdx(hub).GetChiralTag() != expected:
            raise ValueError("three-neighbor prediction differs from actual RDKit")
        odd = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:]) % 2
        seen.add(None if expected not in (CW, CCW) else (expected == CW) != bool(odd))
    return len(seen)


def main(path):
    if rdkit_version != "2025.09.6":
        raise ValueError("requires pinned RDKit 2025.09.6")
    graph, = [g for g in map(json.loads, PANELS.read_text().splitlines()) if g["name"] == "dependent"]
    rows = []
    for sample in graph["samples"]:
        n = len(sample["points"])
        case = dict(sample, name=graph["name"], bonds=graph["bonds"],
                    atoms=["C"]*graph["carbons"] + ["H"]*(n-graph["carbons"]))
        m = prepared(case, False)
        ns = neighbors(m)
        widths = [check_orders(case, ns, h) for h in HUBS]
        reordered = []
        for changed in ((), (7,), (8,), HUBS):
            bonds = list(case["bonds"])
            for hub in changed:
                slots = [i for i, (a, b, _) in enumerate(bonds) if hub in (a, b)]
                third, fourth = slots[2:]
                bonds[third], bonds[fourth] = bonds[fourth], bonds[third]
            reordered.append(prepared(dict(case, bonds=bonds), False))
        for mirror in (0, 1):
            points = xyz(sample["points"], bool(mirror))
            centered = centroid_numerators(points, ns)
            donors_unchanged = all(volume(points, ns[i])*volume(centered, ns[i]) > 0 for i in DONORS)
            cis_unchanged = pairing(points, 0, 1, 7, 8, 2, 5) == pairing(centered, 0, 1, 7, 8, 2, 5)
            if not (donors_unchanged and cis_unchanged):
                raise ValueError("centering changed the intended physical stereochemical inputs")
            for hub in HUBS:
                if any(4*v != volume(centered, ns[hub]) for v in minors(centered, hub, ns[hub])):
                    raise ValueError("centroid subvolume identity failed")
            ref = sample["jmol"][mirror]
            if volume_labels(graph, points)[0] != ref:
                raise ValueError("reference differs from independent signed-volume result")
            baseline, left, right, both = [measured(m, points, 10000, ns, tags) for tags in ((), (7,), (8,), HUBS)]
            by_order = [measured(variant, points, 10000, neighbors(variant), ()) for variant in reordered]
            if by_order != [baseline, left, right, both]:
                raise ValueError("changing only bond record order did not reproduce the tag intervention")
            repaired = measured(m, centered, 40000, ns, ())
            if both != ref or repaired != ref or baseline != sample["rdkit"][mirror]:
                raise ValueError(f"unexpected result at {sample['seed']} mirror {mirror}")
            rows.append((sample["seed"], mirror, ref, baseline, left, right, both, repaired, *widths))
    if len(rows) != 128 or len({r[:2] for r in rows}) != len(rows):
        raise ValueError("incomplete dependent-donor panel")
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["seed", "mirror", "four_ligand", "baseline", "replace7", "replace8", "replace_both",
                         "centroid", "orders7_outcomes", "orders8_outcomes"])
        writer.writerows(rows)
    print("128 coordinate readings, 3072 actual RDKit neighbor permutations")
    print("Accurate assignments or ties, baseline / hub 7 / hub 8 / both / recentered:",
          [sum(r[i] == r[2] for r in rows) for i in range(3, 8)])
    print("Local numbers of distinct order-normalized results at hubs 7,8:", dict(Counter(r[-2:] for r in rows)))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
