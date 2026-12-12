"""Read handed isotope patterns on cubanes with eight pentyl or propyl arms.

A channel labels carbons at a fixed depth. Depth zero is the cage vertex. Each projection
retains the rigid cage's eight local tetrahedral frames. The stereo-free control
deletes both those frames and the 3D coordinates before comparing graphs.
"""

import argparse
import csv
from collections import deque
from itertools import permutations
from pathlib import Path
from random import Random
from typing import NamedTuple

from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi, rdMolDescriptors

LEFT = (105, 129, 36, 24)
RIGHT = tuple(sum(((m >> x) & 1) << (x ^ 7) for x in range(8)) for m in LEFT)
CW, CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW
SINGLE = Chem.BondType.SINGLE


class Scaffold(NamedTuple):
    carbons_per_site: int  # ring vertex followed by the entire linear arm
    depths: range


PENTYL = Scaffold(6, range(1, 5))
PROPYL = Scaffold(4, range(4))


def build(masks, mirror=False, scaffold=PENTYL):
    mol = Chem.RWMol()
    stride, depths = scaffold
    conf = Chem.Conformer(8 * stride)
    conf.Set3D(True)
    for x in range(8):
        xyz = [2 * ((x >> i) & 1) - 1 for i in range(3)]
        for j in range(stride):
            a = Chem.Atom(6)
            if j in depths and (masks[j - depths.start] >> x) & 1:
                a.SetIsotope(13)
            k = mol.AddAtom(a)
            point = [(0.8 + 0.78 * j) * t for t in xyz]
            if j >= 2:
                point[2] += (-1) ** j * 0.16
            if mirror:
                point[0] *= -1
            conf.SetAtomPosition(k, point)
            if j:
                mol.AddBond(k - 1, k, SINGLE)
    for x in range(8):
        for i in range(3):
            y = x ^ (1 << i)
            if x < y:
                mol.AddBond(stride * x, stride * y, SINGLE)
    Chem.SanitizeMol(mol)
    mol.AddConformer(conf)
    Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
    return mol.GetMol()


def native_id(mol, allow_undefined=False):
    value, code, msg, _, _ = rdinchi.MolToInchi(mol, "-W10")
    assert value.startswith("InChI=1S/")
    assert (code == 0 and not msg) or (
        allow_undefined and (code, msg) == (1, "Omitted undefined stereo")
    ), (code, msg)
    return value


def stereo_free(mol):
    copy = Chem.Mol(mol)
    copy.RemoveAllConformers()
    Chem.RemoveStereochemistry(copy)
    assert not any(a.GetChiralTag() for a in copy.GetAtoms())
    return copy


def distances(edges, origin):
    distance = {origin: 0}
    queue = deque([origin])
    while queue:
        current = queue.popleft()
        for nxt in edges[current] - distance.keys():
            distance[nxt] = distance[current] + 1
            queue.append(nxt)
    return distance


def inversion_parity(order):
    return sum(a > b for i, a in enumerate(order) for b in order[i + 1 :]) % 2


def read_frames(mol, scaffold=PENTYL):
    """Enumerate every cube chart using graph distances; transport real chiral tags."""
    stride, depths = scaffold
    atoms = tuple(mol.GetAtoms())
    neighbours = {
        i: tuple(n.GetIdx() for n in a.GetNeighbors()) for i, a in enumerate(atoms)
    }
    assert (
        len(atoms) == 8 * stride
        and mol.GetNumBonds() == len(atoms) + 4
        and len(Chem.GetMolFrags(mol)) == 1
    )
    assert all(
        a.GetAtomicNum() == 6
        and not a.GetAtomMapNum()
        and not a.GetFormalCharge()
        and not a.GetNumRadicalElectrons()
        for a in atoms
    )
    assert all(b.GetBondType() == SINGLE for b in mol.GetBonds())
    cage = {a.GetIdx() for a in atoms if a.IsInRing()}
    assert len(cage) == 8
    edges = {v: set(neighbours[v]) & cage for v in cage}
    lengths = {v: distances(edges, v) for v in cage}
    site_words, first = {}, {}
    used = set(cage)
    for v in cage:
        assert len(edges[v]) == 3 and atoms[v].GetDegree() == 4
        assert atoms[v].GetChiralTag() in (CW, CCW)
        (u,) = set(neighbours[v]) - cage
        first[v] = u
        chain, prev = [], v
        while True:
            assert u not in used
            used.add(u)
            chain.append(atoms[u])
            rest = set(neighbours[u]) - {prev}
            if not rest:
                break
            prev, (u,) = u, rest
        assert [a.GetTotalNumHs() for a in chain] == [2] * (stride - 2) + [3]
        assert all(a.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED for a in chain)
        site = [atoms[v], *chain]
        assert all(a.GetIsotope() in (0, 13) for a in site)
        assert all(a.GetIsotope() == 0 for j, a in enumerate(site) if j not in depths)
        site_words[v] = tuple(site[j].GetIsotope() == 13 for j in depths)
    assert len(used) == len(atoms)

    charts = []
    for origin in cage:
        for basis in permutations(edges[origin]):
            chart = {}
            for v in cage:
                radius = lengths[origin][v]
                x = sum(
                    (lengths[axis][v] < radius) << i for i, axis in enumerate(basis)
                )
                assert x.bit_count() == radius and x not in chart
                chart[x] = v
            signs = set()
            for x, v in chart.items():
                aligned = [chart[x ^ (1 << i)] for i in range(3)]
                assert set(aligned) == edges[v]
                aligned.append(first[v])
                order = [neighbours[v].index(u) for u in aligned]
                sign = int(atoms[v].GetChiralTag() == CW) ^ inversion_parity(order)
                signs.add(sign ^ (x.bit_count() % 2))
            # Relative to the three increasing bit axes, all eight vertex
            # determinants have one sign after correcting for incoming axes.
            (sign,) = signs
            masks = tuple(
                sum(site_words[v][i] << x for x, v in chart.items()) for i in range(4)
            )
            charts.append((masks, sign))
    assert len(charts) == 48
    return sorted(charts)


def cube_maps(left, right):
    counts = [0, 0]
    for axes in permutations(range(3)):
        for delta in range(8):
            images = [
                delta ^ sum(((x >> i) & 1) << axes[i] for i in range(3))
                for x in range(8)
            ]
            moved = tuple(
                sum(((m >> x) & 1) << images[x] for x in range(8)) for m in left
            )
            if moved == right:
                orientation = (delta.bit_count() + inversion_parity(axes)) % 2
                counts[orientation] += 1
    return tuple(counts)


def verify(mol, masks, scaffold=PENTYL):
    expected_frames = read_frames(mol, scaffold)
    assert any(labels == masks for labels, _ in expected_frames)
    native = native_id(mol)
    smiles = Chem.MolToSmiles(mol)
    sdf = Chem.MolToV3KMolBlock(mol) + "$$$$\n"
    shuffled = list(range(mol.GetNumAtoms()))
    Random(405).shuffle(shuffled)
    permuted = Chem.RenumberAtoms(mol, shuffled)
    from_inchi, code, message, _ = rdinchi.InchiToMol(native)
    assert code == 0 and not message, (code, message)
    from_sdf = Chem.MolFromMolBlock(sdf)
    # Rebuild all stereo from the written coordinates independently of the tags.
    from_coords = Chem.Mol(from_sdf)
    Chem.RemoveStereochemistry(from_coords)
    assert from_coords.GetConformer().Is3D()
    Chem.AssignStereochemistryFrom3D(from_coords, replaceExistingTags=True)
    for recovered in (
        permuted,
        from_inchi,
        from_sdf,
        from_coords,
        Chem.MolFromSmiles(smiles),
        Chem.MolFromSmiles(Chem.MolToSmiles(permuted)),
        Chem.MolFromMolBlock(Chem.MolToV3KMolBlock(permuted)),
    ):
        assert (
            recovered is not None
            and read_frames(recovered, scaffold) == expected_frames
        )
        assert native_id(recovered) == native
    free = stereo_free(mol)
    free_id = native_id(free, allow_undefined=True)
    assert "/t" not in free_id
    formula = rdMolDescriptors.CalcMolFormula(mol, separateIsotopes=True)
    heavy = sum(m.bit_count() for m in masks)
    carbon = 8 * scaffold.carbons_per_site
    isotope = f"[13C]{heavy}" if heavy else ""
    assert formula == f"C{carbon - heavy}{isotope}H{2 * carbon - 8}"
    return expected_frames, native, free_id, formula, smiles, sdf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    parser.add_argument(
        "--compact",
        action="store_true",
        help="use propyl arms, retaining isotope channels at depths 0 through 3",
    )
    args = parser.parse_args()
    scaffold = PROPYL if args.compact else PENTYL
    if not __debug__:
        parser.error("run with assertions enabled")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    print(f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}")
    rows = []
    for keep in range(16):
        left, right = (
            tuple(m if (keep >> i) & 1 else 0 for i, m in enumerate(full))
            for full in (LEFT, RIGHT)
        )
        molecules = [
            build(left, scaffold=scaffold),
            build(right, scaffold=scaffold),
            build(left, mirror=True, scaffold=scaffold),
        ]
        outputs = [
            verify(mol, labels, scaffold)
            for mol, labels in zip(molecules, (left, right, left), strict=True)
        ]
        l, r, mir = outputs
        proper, improper = cube_maps(left, right)
        assert bool(proper) == (keep != 15) and improper >= 1
        for index in (0, 1):
            assert (l[index] == r[index]) == bool(proper)
            assert r[index] == mir[index]
            assert (l[index] == mir[index]) == (keep != 15)
        if keep == 15:
            # The only differing character is the inversion flag in the isotope layer.
            isotope_base, separator, hand = l[1].partition("/i")
            assert separator and hand.endswith("/m0/s1")
            assert r[1] == isotope_base + separator + hand[:-6] + "/m1/s1"
        assert l[2:4] == r[2:4] == mir[2:4]
        assert all(
            stereo_free(molecules[0]).HasSubstructMatch(stereo_free(m))
            for m in molecules
        )
        rows.append(
            (
                keep,
                ",".join(
                    str(depth)
                    for i, depth in enumerate(scaffold.depths)
                    if (keep >> i) & 1
                )
                or "-",
                l[3],
                proper,
                improper,
                l[1],
                r[1],
                mir[1],
                l[2],
            )
        )
        if keep == 15 and args.export:
            for name, data in zip(
                ("left", "right", "reflected-left"), outputs, strict=True
            ):
                (args.export / f"cubane-{name}.smi").write_text(data[4] + "\n")
                (args.export / f"cubane-{name}.sdf").write_text(data[5])
    if args.export:
        with (args.export / "isotope-projections.tsv").open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(
                (
                    "mask",
                    "retained_depths",
                    "formula",
                    "proper_left_to_right",
                    "improper_left_to_right",
                    "left_inchi",
                    "right_inchi",
                    "reflected_left_inchi",
                    "stereo_free_inchi",
                )
            )
            writer.writerows(rows)
    print(f"All 16 projections: 15 superposable, one enantiomeric pair, {rows[-1][2]}.")
    print(
        f"Full graph admits {rows[-1][3]} proper and {rows[-1][4]} improper label transports."
    )


if __name__ == "__main__":
    main()
