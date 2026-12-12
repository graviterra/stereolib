"""Round-trip parity-labelled, connected carbon cages and their feature deletions.

Each binary coordinate marks the corresponding methylene in every reporter arm
with carbon-13. The final channel gives the arm's E/Z geometry. Other potential
stereochemistry is unspecified. Exported drawings encode bond geometry in 2D.
"""

import argparse
import csv
from collections import Counter
from itertools import combinations
from math import cos, pi, sin
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi, rdMolDescriptors

SINGLE, DOUBLE = Chem.BondType.SINGLE, Chem.BondType.DOUBLE
OPPOSITE = (Chem.BondStereo.STEREOTRANS, Chem.BondStereo.STEREOE)
SAME = (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ)
UNKNOWN = (Chem.BondStereo.STEREOANY, Chem.BondStereo.STEREONONE)


def core_size(rank, cubane):
    return 1 if cubane else rank + 1


def site_value(x, rank, channels, target):
    return (
        tuple(int(bool(x & (1 << i))) if i in channels else 0 for i in range(rank)),
        (int(x.bit_count() % 2) ^ target) if rank in channels else -1,
    )


def build(rank, channels, target, cubane):
    size = 1 << rank
    core = core_size(rank, cubane)
    stride = core + rank + 3
    mol = Chem.RWMol()
    drawing = Chem.Conformer(stride * size)
    drawing.Set3D(False)
    radius = 3 * size
    for x in range(size):
        labels, ez = site_value(x, rank, channels, target)
        start = x * stride
        th = 2 * pi * x / size

        # Separate reporter drawings around a circle to preserve all E/Z frames.
        def point(i, u, v, th=th):
            drawing.SetAtomPosition(
                i,
                (
                    (radius + u) * cos(th) - v * sin(th),
                    (radius + u) * sin(th) + v * cos(th),
                    0,
                ),
            )

        for j in range(stride):
            a = Chem.Atom(6)
            if core <= j < core + rank and labels[j - core]:
                a.SetIsotope(13)
            idx = mol.AddAtom(a)
            if j < core:
                # Last vertex of this cycle is the subdividing anchor.
                phi = 2 * pi * (j + 1) / core
                point(idx, cos(phi), sin(phi))
            elif j < core + rank:
                point(idx, 2 + j - core, 0.6)
            else:
                pos = j - core - rank
                point(
                    idx, rank + 2 + pos, (0.6 if ez != 1 else -0.6) if pos == 2 else 0
                )
        if not cubane:
            # The anchor separates ports rank-1 and 0.
            for j in range(core):
                mol.AddBond(start + j, start + (j + 1) % core, SINGLE)
        for j in range(core - 1, stride - 1):
            mol.AddBond(
                start + j, start + j + 1, DOUBLE if j == core + rank else SINGLE
            )
        bond = mol.GetBondBetweenAtoms(start + core + rank, start + core + rank + 1)
        if ez < 0:
            bond.SetStereo(Chem.BondStereo.STEREOANY)
        else:
            bond.SetStereoAtoms(start + core + rank - 1, start + core + rank + 2)
            bond.SetStereo(OPPOSITE[0] if ez else SAME[0])
    for x in range(size):
        for i in range(rank):
            y = x ^ (1 << i)
            if x < y:
                port = 0 if cubane else i
                mol.AddBond(x * stride + port, y * stride + port, SINGLE)
    Chem.SanitizeMol(mol)
    mol.AddConformer(drawing)
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol.GetMol()


def read_arms(mol, rank, cubane):
    """Read arms in intrinsically determined order, independent of input indices."""
    size = 1 << rank
    assert len(Chem.GetMolFrags(mol)) == 1
    assert mol.GetNumAtoms() == size * (core_size(rank, cubane) + rank + 3)
    atoms = tuple(mol.GetAtoms())
    assert all(
        a.GetAtomicNum() == 6
        and not a.GetFormalCharge()
        and not a.GetNumRadicalElectrons()
        and not a.GetAtomMapNum()
        and a.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED
        for a in atoms
    )
    assert max(a.GetDegree() for a in atoms) == (4 if cubane else 3)
    assert sum(b.GetBondType() == DOUBLE for b in mol.GetBonds()) == size
    core = {a.GetIdx() for a in atoms if a.IsInRing()}
    assert len(core) == core_size(rank, cubane) * size
    assert all(atoms[i].GetIsotope() == 0 for i in core)
    used, table = set(), Counter()
    for end in (a for a in atoms if a.GetDegree() == 1):
        path = [end.GetIdx()]
        while path[-1] not in core:
            (nxt,) = (
                a.GetIdx()
                for a in atoms[path[-1]].GetNeighbors()
                if len(path) == 1 or a.GetIdx() != path[-2]
            )
            path.append(nxt)
        chain = list(reversed(path[:-1]))
        assert len(chain) == rank + 3 and not used.intersection(chain)
        used.update(chain)
        assert [atoms[i].GetTotalNumHs() for i in chain] == [2] * rank + [1, 1, 3]
        assert all(atoms[i].GetIsotope() in (0, 13) for i in chain[:rank])
        assert all(atoms[i].GetIsotope() == 0 for i in chain[rank:])
        bond = mol.GetBondBetweenAtoms(chain[rank], chain[rank + 1])
        assert bond.GetBondType() == DOUBLE
        tag = bond.GetStereo()
        if tag in UNKNOWN:
            ez = -1
        else:
            assert tag in OPPOSITE + SAME
            refs = (chain[rank - 1], chain[rank + 2])
            if bond.GetBeginAtomIdx() != chain[rank]:
                refs = refs[::-1]
            assert tuple(bond.GetStereoAtoms()) == refs
            ez = int(tag in OPPOSITE)
        table[tuple(int(atoms[i].GetIsotope() == 13) for i in chain[:rank]), ez] += 1
    assert used.union(core) == set(range(len(atoms))) and table.total() == size
    return table


def native_id(mol):
    value, code, message, _, _ = rdinchi.MolToInchi(mol, "-W10")
    assert value.startswith("InChI=1S/") and code in (0, 1), (code, message)
    assert not message or set(message.split("; ")) <= {"Omitted undefined stereo"}, (
        message
    )
    return value


def verify(rank, channels, target, cubane):
    source = build(rank, channels, target, cubane)
    expected = Counter(site_value(x, rank, channels, target) for x in range(1 << rank))
    return verify_records(source, lambda mol: read_arms(mol, rank, cubane), expected)


def verify_records(source, reader, expected):
    n = source.GetNumAtoms()
    assert reader(source) == expected
    ids = list(range(n))
    Random(404).shuffle(ids)
    shuffled = Chem.RenumberAtoms(source, ids)
    value = native_id(source)
    assert native_id(shuffled) == value
    smiles = Chem.MolToSmiles(source)
    shuffled_smiles = Chem.MolToSmiles(shuffled)
    block = Chem.MolToV3KMolBlock(source)
    from_id, code, message, _ = rdinchi.InchiToMol(value)
    assert code == 0, (code, message)
    for m in (
        from_id,
        Chem.MolFromSmiles(smiles),
        Chem.MolFromSmiles(shuffled_smiles),
        Chem.MolFromMolBlock(block, removeHs=False),
        shuffled,
    ):
        assert m is not None and reader(m) == expected
        assert native_id(m) == value
    return (
        value,
        smiles,
        block,
        rdMolDescriptors.CalcMolFormula(source, separateIsotopes=True),
        shuffled_smiles,
    )


def translation(left, right, rank, lost):
    stride, remainder = divmod(left.GetNumAtoms(), 1 << rank)
    assert not remainder and left.GetNumAtoms() == right.GetNumAtoms()
    delta = (1 << lost) if lost < rank else 0

    def transport(atom):
        site, port = divmod(atom, stride)
        return (site ^ delta) * stride + port

    for a in left.GetAtoms():
        b = right.GetAtomWithIdx(transport(a.GetIdx()))
        assert (a.GetAtomicNum(), a.GetIsotope()) == (b.GetAtomicNum(), b.GetIsotope())
    for b in left.GetBonds():
        u, v = transport(b.GetBeginAtomIdx()), transport(b.GetEndAtomIdx())
        image = right.GetBondBetweenAtoms(u, v)
        assert (
            image.GetBondType() == b.GetBondType()
            and image.GetStereo() == b.GetStereo()
        )
        if b.GetStereo() not in UNKNOWN:
            refs = tuple(transport(i) for i in b.GetStereoAtoms())
            assert tuple(image.GetStereoAtoms()) == (
                refs if u == image.GetBeginAtomIdx() else refs[::-1]
            )


def run(rank, cubane, export):
    name = "cubane" if cubane else f"port-cycle-r{rank}"
    fields = tuple(range(rank + 1))
    rows = []
    order_changes = []
    for width in range(rank + 2):
        for keep in combinations(fields, width):
            results = [verify(rank, keep, side, cubane) for side in (False, True)]
            l, r = results
            assert l[3] == r[3]
            assert (l[0] == r[0]) == (width < rank + 1)
            if width < rank + 1:
                omitted = next(i for i in fields if i not in keep)
                translation(
                    build(rank, keep, False, cubane),
                    build(rank, keep, True, cubane),
                    rank,
                    omitted,
                )
            elif export:
                for mode, result in zip(("source", "target"), results, strict=True):
                    (export / f"{name}-{mode}.sdf").write_text(result[2] + "$$$$\n")
                    (export / f"{name}-{mode}.smi").write_text(result[1] + "\n")
            label = (
                ",".join("E/Z" if i == rank else f"13C-{i + 1}" for i in keep) or "-"
            )
            rows.append((name, label, l[3], l[0], r[0]))
            for side, result in zip(("source", "target"), results, strict=True):
                if result[1] != result[4]:
                    order_changes.append((label, side, result[1], result[4]))
    if export and order_changes:
        with (export / f"{name}-smiles-order.tsv").open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(
                ("features", "side", "input_order_smiles", "shuffled_order_smiles")
            )
            writer.writerows(order_changes)
    print(
        f"{name}: {len(rows)} projections, {rows[-1][2]} fully specified reporter formula; "
        f"{len(order_changes)} atom-order SMILES string changes with conserved identifier",
        flush=True,
    )
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ranks", type=int, nargs="+", default=[3, 4, 5])
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if not __debug__ or min(args.ranks) < 3:
        parser.error("requires assertions and ranks of at least three")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    print(f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}", flush=True)
    rows = run(3, True, args.export)
    for rank in args.ranks:
        rows.extend(run(rank, False, args.export))
    if args.export:
        with (args.export / "projections.tsv").open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(
                ("core", "features", "formula", "source_inchi", "target_inchi")
            )
            writer.writerows(rows)


if __name__ == "__main__":
    main()
