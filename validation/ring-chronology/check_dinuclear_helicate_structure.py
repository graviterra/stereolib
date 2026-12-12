"""Reconstruct both Fe(III) and Co(III) helicates and mesocates of Zhang & Dolphin.

Requires NumPy and Gemmi (tested with 0.7.4). Uses the deposited symmetry
operators and coordinates, recovers the three covalent bridging strands per
molecule, and checks every complex in the complete crystallographic unit cell.
All four deposits are centrosymmetric; the observable is relative metal hand.
"""

from collections import Counter
from gzip import decompress
from hashlib import sha256
from itertools import combinations
from pathlib import Path

import gemmi
import numpy as np


ROOT = Path(__file__).with_name("dinuclear-helicate-structures")
# Hashes are of the decompressed, original COD CIFs.
CASES = {
    7105037: ("41ef59790a78eaf110c67e5f64d8691886a99bf3846e9df65869b3b0dbd03e29",
              "FeHex", 7.96476, (116.57746, 122.45481)),
    7105038: ("8e5480fcd1759b77cfe3ed5e97173af25af99a0938dbdad0761067d11da5f5b8",
              "FeMeso", 8.14010, (119.27562, 119.27562)),
    7105039: ("99b203fde026af9fabce3b976f4fa6199aa00c41dc29d702595b46c7cf5deafd",
              "CoHex", 7.81726, (106.28944, 112.54505)),
    7105040: ("e4f6aae3cb6424c5deb3c469ce515fcb5bd0fa6550c7bc886129cbf639933e40",
              "CoMeso", 8.13813, (114.29978, 114.29978)),
}


def read_sites(number, digest):
    raw = decompress((ROOT / f"{number}.cif.gz").read_bytes())
    assert sha256(raw).hexdigest() == digest
    block = gemmi.cif.read_string(raw).sole_block()
    assert block.name == str(number)
    assert gemmi.cif.as_string(block.find_value("_journal_paper_doi")).lower() == "10.1039/b913231g"
    value = gemmi.cif.as_number
    lengths = [value(block.find_value("_cell_length_" + x)) for x in "abc"]
    angles = [value(block.find_value("_cell_angle_" + x)) for x in ("alpha", "beta", "gamma")]
    cell = np.array(gemmi.UnitCell(*lengths, *angles).orth.mat)
    ops = [gemmi.Op(gemmi.cif.as_string(v)) for v in block.find_values("_symmetry_equiv_pos_as_xyz")]
    assert np.linalg.det(cell) > 0 and any(op.triplet() == "-x,-y,-z" for op in ops)

    sites, elements = [], []
    fields = ["label", "type_symbol", "fract_x", "fract_y", "fract_z", "occupancy"]
    for label, element, x, y, z, occupancy in block.find("_atom_site_", fields):
        if element not in ("N", "C", "Fe", "Co") or value(occupancy) <= 0.5:
            continue
        assert element == "C" or value(occupancy) == 1
        original = list(map(value, (x, y, z)))
        copies = []
        for op in ops:
            new = np.array(op.apply_to_xyz(original)) % 1
            # Special-position coordinates such as 0.6667 have rounded images.
            if all(np.linalg.norm(cell @ ((new-v) - np.rint(new-v))) > 0.015 for v in copies):
                copies.append(new)
        sites.extend(copies)
        elements.extend([element]*len(copies))
    return np.array(sites), elements, cell, gemmi.cif.as_string(block.find_value("_cod_data_source_block"))


def components(graph, members):
    pending = set(members)
    groups = []
    while pending:
        group = [min(pending)]
        pending.remove(group[0])
        for v in group:
            fresh = graph[v] & pending
            group.extend(sorted(fresh))
            pending -= fresh
        groups.append(set(group))
    return groups


def ligand_pairs(graph, strand, elements):
    assert sum(len(graph[v]) for v in strand) == 2*34
    donors = sorted(v for v in strand if elements[v] == "N")
    lengths = {}
    for i, donor in enumerate(donors):
        queue, distance = [donor], {donor: 0}
        for v in queue:
            for w in graph[v] - distance.keys():
                distance[w] = distance[v] + 1
                queue.append(w)
        for other in donors[i+1:]:
            lengths[donor, other] = distance[other]
    assert sorted(lengths.values()) == [4, 4, 6, 9, 9, 12]
    return {pair for pair, n in lengths.items() if n == 4}


def unwrapped(graph, vertices, sites, cell, root):
    # Lift every edge through its short cell image. Equal integer shifts on
    # repeated visits certify that all three ligands join the SAME two physical
    # metal copies, rather than a periodically extended network.
    queue = [root]
    shifts = {root: np.zeros(3, dtype=int)}
    for v in queue:
        for w in graph[v]:
            proposed = shifts[v] - np.rint(sites[w] - sites[v]).astype(int)
            if w in shifts:
                assert np.array_equal(shifts[w], proposed)
            else:
                shifts[w] = proposed
                queue.append(w)
    assert set(shifts) == vertices
    return {v: cell @ (sites[v] + shifts[v]) for v in vertices}


def scores(pairs):
    a, b = np.transpose(pairs, (1, 0, 2))
    d, u = a - b, a + b
    return np.array([(d[i] @ d[j]) * (np.cross(d[i], d[j]) @ (u[i] - u[j]))
                     for i, j in combinations(range(3), 2)])


def check(number, digest, source, distance, bounds):
    sites, elements, cell, source_block = read_sites(number, digest)
    assert source == source_block
    deltas = sites[None, :, :] - sites[:, None, :]
    distances = np.linalg.norm((deltas - np.rint(deltas)) @ cell.T, axis=2)
    # Every possible 2.35 A bond is less than half a cell in every fractional
    # component, so no competing translation can also satisfy the cutoff.
    assert np.max(np.linalg.norm(np.linalg.inv(cell), axis=1)) * 2.35 < 0.5
    metals = {i for i, z in enumerate(elements) if z in ("Co", "Fe")}
    ligand_atoms = set(range(len(sites))) - metals
    graph = [set() for _ in sites]
    for i, j in combinations(sorted(ligand_atoms), 2):
        if 1.15 < distances[i, j] < 1.70:
            graph[i].add(j)
            graph[j].add(i)
    strands = [g for g in components(graph, ligand_atoms) if any(elements[i] == "N" for i in g)]
    assert len(strands) == 6
    assert all(Counter(elements[i] for i in g) == {"C": 27, "N": 4} for g in strands)
    paired_by_connectivity = set.union(*(ligand_pairs(graph, s, elements) for s in strands))
    for i in metals:
        donors = {j for j in ligand_atoms if elements[j] == "N" and 1.70 < distances[i, j] < 2.35}
        assert len(donors) == 6
        graph[i] = donors
        for j in donors:
            graph[j].add(i)

    poses = [g for g in components(graph, range(len(sites))) if g & metals]
    assert len(poses) == 2
    all_hands = []
    for pose in poses:
        left, right = sorted(pose & metals)
        inside = [s for s in strands if s <= pose]
        assert len(inside) == 3 and pose == set.union({left, right}, *inside)
        pos = unwrapped(graph, pose, sites, cell, left)
        assert np.isclose(np.linalg.norm(pos[left] - pos[right]), distance, rtol=0, atol=1e-5)
        readings = []
        for m in (left, right):
            pairs = []
            for strand in inside:
                a, b = sorted(graph[m] & strand)
                assert (a, b) in paired_by_connectivity
                pairs.append([pos[a]-pos[m], pos[b]-pos[m]])
            pts = np.array(pairs)
            ts = scores(pts)
            assert np.all(ts > 0) or np.all(ts < 0)
            assert np.allclose(scores(pts * [-1, 1, 1]), -ts)
            assert np.allclose(scores(pts[:, ::-1]), ts)
            readings.append(ts)
        hands = tuple(int(np.sign(t[0])) for t in readings)
        assert (hands[0] == hands[1]) == source.endswith("Hex")
        magnitudes = np.abs(readings)
        assert np.allclose([magnitudes.min(), magnitudes.max()], bounds, rtol=0, atol=1e-5)
        if not all_hands:
            print(f"COD {number} ({source}), {distance:.5f} A: "
                  + " / ".join(", ".join(f"{x:+.3f}" for x in t) for t in readings) + " A^5")
        all_hands.append(hands)
    if source.endswith("Hex"):
        assert set(all_hands) == {(-1, -1), (1, 1)}
    else:
        assert all(l == -r for l, r in all_hands)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    for number, values in CASES.items():
        check(number, *values)
