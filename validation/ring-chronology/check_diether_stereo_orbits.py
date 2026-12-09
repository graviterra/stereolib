"""Count saturated diether stereo/topology pairs, validate 48 MMFF endpoints and six GFN anchors.

Default replay reads the deposited six-decimal V3000 multirecord SDF. Use
--regenerate NEW_FILE.sdf.gz to reproduce the entire MMFF packet. No quantum jobs.
"""

import argparse
import gzip
import hashlib
import random
import sys
from collections import Counter, defaultdict
from itertools import product
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_ring_linking import embedded
from check_diether_hydrogenation import (
    DATA,
    HUBS,
    PARENTS,
    SIGN,
    coords_from_xyz,
    edges,
    exact_heavy,
    faces,
    geometric_codes,
    labels,
    load_parent,
    prepare,
    sign,
)
from check_whitehead_cleavage_embedding import verify
from rdkit import Chem
from rdkit.Chem import AllChem

PACKET = DATA / "mmff-stereo-orbits.sdf.gz"
LETTERS = {"".join(word) for word in product("RS", repeat=4)}


def orbit(code):
    return min(code, code[::-1])


def constitutional(m):
    g = Chem.RemoveHs(m)
    Chem.RemoveStereochemistry(g)
    return g


def all_maps(target, query):
    maps = target.GetSubstructMatches(
        query, uniquify=False, useChirality=False, maxMatches=128
    )
    assert query.GetNumAtoms() == target.GetNumAtoms() == 72
    assert query.GetNumBonds() == target.GetNumBonds() == 74
    assert len(maps) == 2
    assert {tuple(row[i] for i in HUBS) for row in maps} == {HUBS, HUBS[::-1]}


def write_record(m, tag, local):
    m.SetProp("_Name", f"MMFF94 {tag} {local}; tetrahedral atom order 19,33,43,57")
    opts = Chem.MolWriterParams()
    opts.forceV3000 = True
    opts.precision = 6
    return (
        Chem.MolToMolBlock(m, opts)
        + f">  <ParentState>\n{tag}\n\n>  <OrderedCIP>\n{local}\n\n$$$$\n"
    ).encode()


def regenerate(path):
    if path.exists():
        raise FileExistsError(path)
    rows = []
    with TemporaryDirectory() as tmp:
        for tag in SIGN:
            for local, (seed, _, _) in sorted(faces(load_parent(tag)).items()):
                folder = Path(tmp) / tag / local
                prepare(seed, folder)
                rows.append(
                    write_record(
                        coords_from_xyz(seed, folder / "start.xyz"), tag, local
                    )
                )
    path.write_bytes(gzip.compress(b"".join(rows), mtime=0))


def checks():
    packet_hash = (DATA / "MMFF-SHA256SUMS").read_text().split()
    assert packet_hash == [hashlib.sha256(PACKET.read_bytes()).hexdigest(), PACKET.name]
    canon = defaultdict(set)
    cells = Counter()
    starts_by_parent = {}
    graph = None
    upper_gradient = 0
    with gzip.open(PACKET, "rb") as fh:
        for rec in Chem.ForwardSDMolSupplier(fh, removeHs=False):
            assert rec is not None
            tag, local = rec.GetProp("ParentState"), rec.GetProp("OrderedCIP")
            assert tag in SIGN and local in LETTERS
            if tag not in starts_by_parent:
                parent = load_parent(tag)
                variants = faces(parent)
                g = constitutional(variants["RRRR"][0])
                if graph is None:
                    graph = g
                all_maps(g, graph)
                all_maps(g, g)
                starts_by_parent[tag] = (variants, parent)
            variants, parent = starts_by_parent[tag]
            seed = variants[local][0]
            assert tuple(a.GetAtomicNum() for a in rec.GetAtoms()) == tuple(
                a.GetAtomicNum() for a in seed.GetAtoms()
            )
            assert edges(seed) == edges(rec)
            assert all(b.GetBondType() == Chem.BondType.SINGLE for b in rec.GetBonds())
            assert rec.GetNumAtoms() == 208 and rec.GetNumBonds() == 210
            expected = dict(zip(HUBS, local, strict=True))
            for m in (seed, rec):
                assert labels(m) == geometric_codes(m) == expected
                assert sign(m) == sign(m, True) == SIGN[tag]
                xyz = [
                    tuple(round(v * 1_000_000) for v in pt)
                    for pt in m.GetConformer().GetPositions()
                ]
                embedded(xyz, tuple(edges(m)))
            # Bond-pair separation over the entire interpolation on the heavy
            # skeleton only; explicit H endpoints were checked individually above.
            heavy = Chem.RemoveHs(parent)
            src = PARENTS / f"diether-{tag}-24.xyz"
            start = exact_heavy(src)
            den = lcm(1_000_000, *(v.denominator for pt in start for v in pt))
            a = [tuple(int(v * den) for v in pt) for pt in start]
            b = [
                tuple(v * (den // 1_000_000) for v in pt)
                for atom, pt in zip(rec.GetAtoms(), xyz, strict=True)
                if atom.GetAtomicNum() != 1
            ]
            assert verify(a, b, edges(heavy)) == 2701
            ff = AllChem.MMFFGetMoleculeForceField(
                rec, AllChem.MMFFGetMoleculeProperties(rec), nonBondedThresh=100
            )
            grad = np.array(ff.CalcGrad())
            rms = float(np.sqrt(np.mean(grad**2)))
            upper_gradient = max(upper_gradient, rms)
            assert rms < 0.006
            ids = Chem.MolToSmiles(Chem.RemoveHs(rec)), Chem.MolToInchi(rec)
            order = list(range(rec.GetNumAtoms()))
            random.Random(37).shuffle(order)
            ren = Chem.RenumberAtoms(rec, order)
            restored = labels(ren)
            assert {order[i]: c for i, c in restored.items()} == expected and sign(
                ren
            ) == SIGN[tag]
            assert ids == (Chem.MolToSmiles(Chem.RemoveHs(ren)), Chem.MolToInchi(ren))
            canon[orbit(local)].add(ids)
            cells[tag, local] += 1
            if local in ("RRRR", "RSRS"):
                anchor = DATA / f"{tag}-{local.lower()}.start.xyz"
                assert (
                    Chem.MolToXYZBlock(rec).splitlines()[2:]
                    == anchor.read_text().splitlines()[2:]
                )
    assert cells == Counter({(tag, c): 1 for tag in SIGN for c in LETTERS})
    assert set(canon) == {orbit(c) for c in LETTERS} and len(canon) == 10
    assert all(len(items) == 1 for items in canon.values())
    ids = {next(iter(items)) for items in canon.values()}
    assert len({a for a, _ in ids}) == len({b for _, b in ids}) == 10
    switch = str.maketrans("RS", "SR")
    assert len({o for o in canon if orbit(o.translate(switch)) == o}) == 2
    table = (DATA / "mmff-orbit-identifiers.tsv").read_text().splitlines()[1:]
    assert len(table) == len(canon)
    for row in table:
        o, rev, reflected, key, smiles, inchi = row.split("\t")
        assert rev == o[::-1] and reflected == orbit(o.translate(switch))
        assert {(smiles, inchi)} == canon[o] and key == Chem.InchiToInchiKey(inchi)
    print(
        "48 MMFF models; every complete graph embedded, 10 distinct conventional stereochemical identifiers."
    )
    print(
        "All 10 sit in each of three ring states: at least 30 proper-isotopy classes with configurations retained."
    )
    print(
        f"Six sets of Cartesian coordinates match their GFN2 starts byte-for-byte; max released MMFF gradient RMS {upper_gradient:.6f} kcal/mol/Å."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--regenerate", type=Path)
    args = p.parse_args()
    if args.regenerate:
        regenerate(args.regenerate)
    else:
        checks()
