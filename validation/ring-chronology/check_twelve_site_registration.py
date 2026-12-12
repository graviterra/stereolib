"""Four jointly registered channels on a C48 ring; --export DIR saves both records and the table.

Number the -CH2-CH=CH-CH2- motifs from 0 through 11. In the source, A is E
at 0 modulo 3 and Z elsewhere, B marks both vinyl carbons with 13C at 1
modulo 3, C replaces both vinyl hydrogens by D at 0 modulo 4, and D marks
both flanking methylenes with 13C at 1 modulo 4. The target shifts B to 2
modulo 3. Omitting A leaves every alkene unspecified. Omitting an isotope
channel returns its atoms to natural isotope abundance. The registration
column lists every map i -> sign*i + shift modulo 12 from source to target.
"""

import argparse
import csv
from collections import Counter
from itertools import combinations, product
from math import cos, pi, sin
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi

N = 12
CHANNELS = "ABCD"
SINGLE, DOUBLE = Chem.BondType.SINGLE, Chem.BondType.DOUBLE
CIS = (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ)
TRANS = (Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)


def pattern(target, keep):
    residues = ((3, 0), (3, 2 if target else 1), (4, 0), (4, 1))
    return tuple(
        tuple(
            k in keep and i % m == r
            for k, (m, r) in zip(CHANNELS, residues, strict=True)
        )
        for i in range(N)
    )


def actions(left, right):
    n = len(left)
    assert n == len(right) and n
    return {
        (sign, shift)
        for sign, shift in product((-1, 1), range(n))
        if all(left[i] == right[(sign * i + shift) % n] for i in range(n))
    }


def drawing_point(site, x, y, n):
    """Place coordinates in the tangential frame of one alkene in the ring drawing."""
    t = 2 * pi * site / n
    return ((9 + y) * cos(t) - x * sin(t), (9 + y) * sin(t) + x * cos(t), 0)


def molecule(rows, geometry):
    """Give each alkene its two flanking methylenes; both ends get each local isotope."""
    mol = Chem.RWMol()
    points = []
    n = len(rows)
    for i, (opposite, vinyl, _, flank) in enumerate(rows):
        # Independent local 2D frames keep both sides of every configured alkene
        # readable in the exported V3000 drawing. Spacers connect consecutive frames.
        h = -1 if opposite else 1
        for x, y, marked in [
            (-1.55, 1, flank),
            (-0.65, 0, vinyl),
            (0.65, 0, vinyl),
            (1.55, h, flank),
        ]:
            a = Chem.Atom(6)
            if marked:
                a.SetIsotope(13)
            mol.AddAtom(a)
            points.append(drawing_point(i, x, y, n))
    for j in range(4 * n):
        mol.AddBond(j, (j + 1) % (4 * n), DOUBLE if j % 4 == 1 else SINGLE)
    for i, (opposite, _, deuterium, _) in enumerate(rows):
        p = 4 * i
        bond = mol.GetBondBetweenAtoms(p + 1, p + 2)
        if geometry:
            bond.SetStereoAtoms(p, p + 3)
            bond.SetStereo(TRANS[0] if opposite else CIS[0])
        else:
            bond.SetStereo(Chem.BondStereo.STEREOANY)
        if deuterium:
            for j, x, y in [(1, -1.28, -1), (2, 1.28, 1 if opposite else -1)]:
                d = Chem.Atom(1)
                d.SetIsotope(2)
                mol.AddBond(p + j, mol.AddAtom(d), SINGLE)
                points.append(drawing_point(i, x, y, n))
    Chem.SanitizeMol(mol)
    conf = Chem.Conformer(mol.GetNumAtoms())
    conf.Set3D(False)
    for idx, pt in enumerate(points):
        conf.SetAtomPosition(idx, pt)
    mol.AddConformer(conf)
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol.GetMol()


def read_channels(mol, geometry, n=N):
    """Read an arbitrary cyclic order starting with any reconstructed C=C, then register it."""
    carbons = {a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 6}
    ds = {
        a.GetIdx()
        for a in mol.GetAtoms()
        if a.GetAtomicNum() == 1 and a.GetIsotope() == 2
    }
    assert len(carbons) == 4 * n and len(carbons) + len(ds) == mol.GetNumAtoms()
    assert all(mol.GetAtomWithIdx(j).GetDegree() == 1 for j in ds)
    axes = [b for b in mol.GetBonds() if b.GetBondType() == DOUBLE]
    assert len(axes) == n and mol.GetNumBonds() == mol.GetNumAtoms()

    def neighbors(i):
        return {a.GetIdx() for a in mol.GetAtomWithIdx(i).GetNeighbors()}

    first = axes[0]
    u, v = first.GetBeginAtomIdx(), first.GetEndAtomIdx()
    (prev,) = (neighbors(u) & carbons) - {v}
    order = [prev, u, v]
    while len(order) < len(carbons):
        (nxt,) = (neighbors(order[-1]) & carbons) - {order[-2]}
        order.append(nxt)
    assert set(order) == carbons and order[0] in neighbors(order[-1])
    rows = []
    for i in range(0, len(order), 4):
        left_flank, u, v, right_flank = order[i : i + 4]
        for j in (left_flank, u, v, right_flank):
            a = mol.GetAtomWithIdx(j)
            assert (
                a.GetIsotope() in (0, 13)
                and not a.GetFormalCharge()
                and not a.GetNumRadicalElectrons()
            )
            assert a.GetTotalNumHs(includeNeighbors=True) == (1 if j in (u, v) else 2)
        left, right = (mol.GetAtomWithIdx(j).GetIsotope() for j in (u, v))
        flank_l, flank_r = (
            mol.GetAtomWithIdx(j).GetIsotope() for j in (left_flank, right_flank)
        )
        assert (
            left == right
            and flank_l == flank_r
            and not ((neighbors(left_flank) | neighbors(right_flank)) & ds)
        )
        dl, dr = len(neighbors(u) & ds), len(neighbors(v) & ds)
        assert dl == dr and dl in (0, 1)
        bond = mol.GetBondBetweenAtoms(u, v)
        assert bond.GetBondType() == DOUBLE
        stereo = bond.GetStereo()
        if geometry:
            assert stereo in CIS + TRANS
            refs = tuple(bond.GetStereoAtoms())
            if bond.GetBeginAtomIdx() == v:
                refs = refs[::-1]
            assert (
                len(refs) == 2
                and refs[0] in neighbors(u) - {v}
                and refs[1] in neighbors(v) - {u}
            )
            opposite = (
                (stereo in TRANS) ^ (refs[0] != left_flank) ^ (refs[1] != right_flank)
            )
        else:
            assert stereo in (Chem.BondStereo.STEREONONE, Chem.BondStereo.STEREOANY)
            opposite = False
        rows.append((opposite, bool(left), bool(dl), bool(flank_l)))
    return tuple(rows)


def standard(mol):
    value, code, message, _, _ = rdinchi.MolToInchi(mol)
    assert value.startswith("InChI=1S/") and (code, message) in {
        (0, ""),
        (1, "Omitted undefined stereo"),
    }, (code, message)
    return value


def landmark_distance(readings):
    """Cyclic separation of the unique E/D alkene and the fully 13C-marked motif."""
    (ed,) = (i for i, (opposite, _, deuterated, _) in enumerate(readings) if opposite and deuterated)
    (carbon,) = (i for i, (_, vinyl, _, flank) in enumerate(readings) if vinyl and flank)
    return min((ed-carbon) % len(readings), (carbon-ed) % len(readings))


def verify(rows, keep):
    m = molecule(rows, "A" in keep)
    indices = list(range(m.GetNumAtoms()))
    Random(457).shuffle(indices)
    shuffled = Chem.RenumberAtoms(m, indices)
    value = standard(m)
    assert standard(shuffled) == value
    tags_only = Chem.Mol(m)
    tags_only.RemoveAllConformers()
    assert standard(tags_only) == value
    restored, code, message, _ = rdinchi.InchiToMol(value)
    assert (
        (code, message) == (0, "")
        and restored is not None
        and standard(restored) == value
    )
    block = Chem.MolToV3KMolBlock(m) + "$$$$\n"
    sdf = Chem.MolFromMolBlock(block.split("$$$$")[0], removeHs=False)
    assert sdf is not None and standard(sdf) == value
    for reading in (m, shuffled, restored, sdf):
        assert actions(rows, read_channels(reading, "A" in keep, len(rows))), keep
    return value, block


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    rows = []
    structures = []
    for n in range(5):
        for kept in combinations(CHANNELS, n):
            keep = "".join(kept)
            left, right = pattern(False, keep), pattern(True, keep)
            maps = sorted(actions(left, right))
            assert bool(maps) == (n < 4)
            if n == 3:
                expected = {
                    "ABC": (-1, 0),
                    "ABD": (-1, 6),
                    "ACD": (1, 0),
                    "BCD": (1, 4),
                }
                assert maps == [expected[keep]]
            results = [verify(p, keep) for p in (left, right)]
            assert (results[0][0] == results[1][0]) == bool(maps), keep
            if n == 4:
                structures = [block for _, block in results]
                for pair in ([rdinchi.InchiToMol(value)[0] for value, _ in results],
                             [Chem.MolFromMolBlock(block, removeHs=False) for block in structures]):
                    x, y = (read_channels(mol, True) for mol in pair)
                    assert Counter(x) == Counter(y)
                    assert (landmark_distance(x), landmark_distance(y)) == (1, 5)
            rows.append(
                (
                    keep or "-",
                    len(maps),
                    " ".join(f"{s:+d},{t}" for s, t in maps),
                    results[0][0],
                    results[1][0],
                )
            )
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        for name, block in zip(("source", "target"), structures, strict=True):
            (args.export / (name + ".sdf")).write_text(block)
        with (args.export / "identifiers.tsv").open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(
                (
                    "channels",
                    "map_count",
                    "maps_sign_shift",
                    "source_standard_inchi",
                    "target_standard_inchi",
                )
            )
            writer.writerows(rows)
    print(
        f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}: "
        "15 proper channel subsets agree; all four together distinguish the two C48 records."
    )
    print("Registration counts:", " ".join(f"{key}:{count}" for key, count, *_ in rows))
    print("Identical four-feature site counts; landmark separation in repeat units: source 1, target 5.")


if __name__ == "__main__":
    main()
