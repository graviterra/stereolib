"""Read frame orientations and isotope perimeters through independent RDKit paths.

Check the action by full transporters on the 64-state library. The large
files use the canonical common atom order. Raw parity and 3D geometry
are read separately before recovering a class distribution from each file.
"""

import argparse
import sys
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from random import Random

from check_ternary_cover import check_tables, membership
from rdkit import Chem as c
from rdkit import rdBase
from rdkit.Chem import rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from diamond_cycle import construct, write_records
from exact_cover import read_json
from frame_cover import library as fixed_library
from ternary_cover import population, problem

CW, CCW = c.ChiralType.CHI_TETRAHEDRAL_CW, c.ChiralType.CHI_TETRAHEDRAL_CCW


def tags(mol):
    """Express the tagged parity relative to sorted neighbour indices."""
    out = {}
    for a in mol.GetAtoms():
        if a.GetChiralTag():
            assert a.GetChiralTag() in (CW, CCW)
            ns = [b.GetIdx() for b in a.GetNeighbors()]
            odd = sum(x > y for i, x in enumerate(ns) for y in ns[i + 1 :]) % 2
            out[a.GetIdx()] = int(a.GetChiralTag() == CW) ^ odd
    return out


def check_record(m, g, edges, expected):
    """Require the native file parity, geometry and exact isotope cycle."""
    assert m is not None and m.GetNumAtoms() == len(g.points)
    assert m.GetNumBonds() == len(edges) and m.GetNumConformers() == 1
    conf = m.GetConformer()
    assert conf.Is3D()
    m.UpdatePropertyCache(strict=True)
    assert all(
        b.GetBondType() == c.BondType.SINGLE
        and tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) in edges
        for b in m.GetBonds()
    )
    marked = set()
    for a in m.GetAtoms():
        i = a.GetIdx()
        assert a.GetAtomicNum() == 6 and a.GetTotalValence() == 4
        assert (
            not a.GetFormalCharge()
            and not a.GetNumRadicalElectrons()
            and not a.GetAtomMapNum()
        )
        assert a.GetIsotope() in (0, 13)
        if a.GetIsotope():
            marked.add(i)
        assert all(
            abs(100 * t - 89 * z) < 1e-6
            for t, z in zip(conf.GetAtomPosition(i), g.points[i], strict=True)
        )
    p = c.Mol(m)
    p.RemoveAllConformers()
    c.RemoveStereochemistry(p)
    c.AssignAtomChiralTagsFromMolParity(p)
    assert tags(p) == expected
    c.RemoveStereochemistry(m)
    c.AssignAtomChiralTagsFromStructure(m)
    assert tags(m) == expected
    word = g.word(marked)
    assert len(marked) == 62 * len(word) + 38
    assert all(
        sum(n.GetIdx() in marked for n in m.GetAtomWithIdx(i).GetNeighbors()) == 2
        for i in marked
    )
    return word


def maps(x, y):
    images = y.GetSubstructMatches(x, uniquify=False, useChirality=True, maxMatches=217)
    assert len(images) <= 216
    return set(images)


def check_boundaries(path, expected_count, g):
    """These canonical fixtures have fixed-size tables and no data fields."""
    with path.open("rb") as stream:
        for _ in range(expected_count):
            assert stream.readline() == b"Diamond cycle\n"
            for _ in range(3):
                stream.readline()
            assert stream.readline() == b"M  V30 BEGIN CTAB\n"
            assert stream.readline().startswith(b"M  V30 COUNTS ")
            for kind, size in ((b"ATOM", len(g.points)), (b"BOND", len(g.bonds))):
                assert stream.readline() == b"M  V30 BEGIN " + kind + b"\n"
                for i in range(1, size + 1):
                    assert stream.readline().startswith(b"M  V30 %d " % i)
                assert stream.readline() == b"M  V30 END " + kind + b"\n"
            assert stream.readline() == b"M  V30 END CTAB\n"
            assert stream.readline() == b"M  END\n"
            assert stream.readline() == b"$$$$\n"
        assert not stream.read(1)


def transporters(g):
    """Build the constitutional maps independently from ordered arm positions."""
    for choices in product(permutations(range(3)), repeat=len(g.routes)):
        mapping = list(range(len(g.points)))
        for p, perm in zip(g.routes, choices, strict=True):
            for i, j in enumerate(perm):
                for a, b in zip(p[i][2:-2], p[j][2:-2], strict=True):
                    mapping[a] = b
        yield tuple(mapping), choices


def library(folder, write):
    g = construct(3)
    path = folder / "library.sdf"
    words = ["".join(t) for t in product("-012", repeat=3)]
    if write:
        folder.mkdir(parents=True, exist_ok=True)
        write_records(g, dict.fromkeys(words, 1), path)
    check_boundaries(path, len(words), g)
    full = list(c.SDMolSupplier(str(path), sanitize=False, removeHs=False))
    standard = list(c.SDMolSupplier(str(path), removeHs=False))
    edges = set(g.bonds)
    expected = {i: int(v < 0) for i, v in g.frames().items()}
    for word, x, y in zip(words, full, standard, strict=True):
        assert check_record(x, g, edges, expected) == word
        restricted = expected.copy()
        for ch, p in zip(word, g.routes, strict=True):
            if ch == "-":
                for i in (p[0][1], p[0][-2]):
                    del restricted[i]
        assert tags(y) == restricted
    all_maps = list(transporters(g))
    assert len(all_maps) == 216
    compatible = 0
    for i, word in enumerate(words):
        # Compare all maps on every pair of rows with matching active sets.
        # Different active sets cannot map because each block is fixed.
        projected = {}
        proper = {}
        for mapping, choice in all_maps:
            target = "".join(
                "-" if ch == "-" else str(p[int(ch)])
                for p, ch in zip(choice, word, strict=True)
            )
            odd = [p[1] != (p[0] + 1) % 3 for p in choice]
            if not any(odd):
                proper.setdefault(target, set()).add(mapping)
            if all(ch == "-" or not flip for ch, flip in zip(word, odd, strict=True)):
                projected.setdefault(target, set()).add(mapping)
        assert projected.keys() == proper.keys()
        for target, group in projected.items():
            j = words.index(target)
            assert maps(full[i], full[j]) == proper[target]
            assert maps(standard[i], standard[j]) == group
            compatible += 1
    assert compatible == 1000
    print(
        "Three blocks, 64 words, 1000 compatible pairs. All projected and full maps agree with the local rules."
    )
    print(
        "Maps fixing the all-bypass state",
        len(maps(full[0], full[0])),
        len(maps(standard[0], standard[0])),
    )
    rng = Random(1516)
    for _ in range(8):
        order = list(range(len(g.points)))
        rng.shuffle(order)
        inv = {a: i for i, a in enumerate(order)}
        i = rng.randrange(64)
        j = words.index(
            "".join("-" if x == "-" else str((int(x) + 1) % 3) for x in words[i])
        )
        for batch in (full, standard):
            a, b = batch[i], batch[j]
            wanted = {tuple(inv[p[x]] for x in order) for p in maps(a, b)}
            assert (
                wanted
                and maps(c.RenumberAtoms(a, order), c.RenumberAtoms(b, order)) == wanted
            )
    # Changing one stored parity leaves the coordinates untouched.
    bad = path.read_text().split("$$$$")[0].replace("CFG=1", "CFG=2", 1)
    damaged = c.MolFromMolBlock(bad, sanitize=False, removeHs=False)
    assert damaged is not None
    c.RemoveStereochemistry(damaged)
    c.AssignAtomChiralTagsFromMolParity(damaged)
    assert len(set(tags(damaged).items()) - set(expected.items())) == 1
    c.AssignAtomChiralTagsFromStructure(damaged)
    assert tags(damaged) == expected
    print(
        "Eight permutations of the common atom order and a one-CFG disagreement control passed."
    )


def recover(examples, folder, stem):
    p = (
        fixed_library(5)
        if stem == "same"
        else problem(read_json(examples / f"{stem}.json"), stem == "yes")
    )
    g = construct(p.sites)
    edges = set(g.bonds)
    expected = {i: int(v < 0) for i, v in g.frames().items()}
    tables = []
    formulas = set()
    for rhs in range(3):
        path = folder / stem / f"offset-{rhs}.sdf"
        check_boundaries(path, 9 * len(p.rows), g)
        table = Counter()
        for m in c.ForwardSDMolSupplier(str(path), sanitize=False, removeHs=False):
            table[check_record(m, g, edges, expected)] += 1
            formulas.add(rdMolDescriptors.CalcMolFormula(m, separateIsotopes=True))
        assert table == population(p, rhs)
        tables.append(table)
    assert formulas == (
        {"C672[13C]782H2836"} if stem == "same" else {"C504[13C]596H2146"}
    )
    print(
        stem,
        "read",
        sum(sum(t.values()) for t in tables),
        "records,",
        next(iter(formulas)),
        len(expected),
        "frames per molecule",
    )
    if stem == "yes":
        check_tables(tables, p, stem)
    elif stem == "membership":
        membership(tables, p)
    return tables


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    parser.add_argument("chemistry", type=Path)
    parser.add_argument("--write-library", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    print("RDKit", rdBase.rdkitVersion)
    library(args.chemistry, args.write_library)
    for stem in ("yes", "membership"):
        recover(args.examples, args.chemistry, stem)
    from check_frame_cover import replay

    replay(args.examples, recover(args.examples, args.chemistry, "same"))
