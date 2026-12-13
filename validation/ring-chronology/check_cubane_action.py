"""Replay a six-state isotope library on one framed octamethylcubane.

The V3000 records are synthetic 3D graphs with idealized coordinates and
four carbon-13 labels each. Registration uses the common atom ordering,
never SDF properties or titles. This is an action on graph frames, with
no claim about synthesis, energies or experimental observability.

Use --write-dir to create and check the three SDFs or --read-dir for replay.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import factorial, prod
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi, rdMolDescriptors

LEFT = (0, 1, 2, 3, 0, 1)
RIGHT = (0, 1, 2, 3, 1, 0)
FILES = {"library": (1,) * 6, "left": LEFT, "right": RIGHT}
IDENTITY = tuple(range(16))
CW, CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def _states():
    # Even atom indices are cage atoms, odd ones their methyl substituents.
    diagonals = [
        frozenset(2 * x + j for x in (v, 7 - v) for j in (0, 1)) for v in range(4)
    ]
    tetrahedra = [
        frozenset(2 * x for x in range(8) if mask >> x & 1) for mask in (105, 150)
    ]
    return diagonals + tetrahedra


def _xyz(i):
    radius = 1.58 if i % 2 else 0.8
    return tuple(radius * (2 * (i >> axis & 1) - 1) for axis in (1, 2, 3))


def _edges():
    return [(2 * x, 2 * x + 1) for x in range(8)] + [
        (2 * x, 2 * (x ^ bit)) for x in range(8) for bit in (1, 2, 4) if not x & bit
    ]


def _build(state):
    m = Chem.RWMol()
    conf = Chem.Conformer(16)
    conf.Set3D(True)
    for i in IDENTITY:
        atom = Chem.Atom(6)
        if i in state:
            atom.SetIsotope(13)
        m.AddAtom(atom)
        conf.SetAtomPosition(i, _xyz(i))
    for i, j in _edges():
        m.AddBond(i, j, Chem.BondType.SINGLE)
    Chem.SanitizeMol(m)
    m.AddConformer(conf)
    Chem.AssignStereochemistryFrom3D(m, replaceExistingTags=True)
    return Chem.MolToV3KMolBlock(m) + "$$$$\n"


def _write(folder):
    folder.mkdir(parents=True, exist_ok=True)
    blocks = [_build(state) for state in _states()]
    for name, counts in FILES.items():
        text = "".join(b * n for b, n in zip(blocks, counts, strict=True))
        (folder / f"{name}.sdf").write_text(text, encoding="ascii")


def _read(path, size):
    records = path.read_text(encoding="ascii").split("$$$$\n")
    assert len(records) == size + 1 and not records.pop()
    assert all(
        r.startswith("\n") and r.count("M  END\n") == 1 and r.endswith("M  END\n")
        for r in records
    )
    rows = list(Chem.SDMolSupplier(str(path), removeHs=False, strictParsing=True))
    assert len(rows) == size and all(m is not None for m in rows)
    return rows


def _parity(order):
    return sum(x > y for i, x in enumerate(order) for y in order[i + 1 :]) % 2


def _frames(m):
    """Express the reader's local tetrahedral tags in sorted neighbor order."""
    frames = {}
    for a in m.GetAtoms():
        if a.GetDegree() == 1:
            assert a.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED
            continue
        assert a.GetDegree() == 4 and a.GetChiralTag() in (CW, CCW)
        neighbors = tuple(b.GetIdx() for b in a.GetNeighbors())
        sign = int(a.GetChiralTag() == CW) ^ _parity(neighbors)
        frames[a.GetIdx()] = (tuple(sorted(neighbors)), sign)
    assert len(frames) == 8
    return frames


def _record(m, order, frames):
    assert m.GetNumAtoms() == 16 and m.GetNumBonds() == 20
    assert not m.GetStereoGroups() and not Chem.GetMolSubstanceGroups(m)
    assert rdMolDescriptors.CalcMolFormula(m, separateIsotopes=True) == "C12[13C]4H24"
    assert m.GetNumConformers() == 1 and m.GetConformer().Is3D()
    labels = set()
    for i, a in enumerate(m.GetAtoms()):
        assert a.GetAtomicNum() == 6 and a.GetIsotope() in (0, 13)
        assert not (
            a.GetFormalCharge()
            or a.GetAtomMapNum()
            or a.GetNumRadicalElectrons()
            or a.HasQuery()
        )
        assert a.GetTotalNumHs() == 3 * (order[i] % 2)
        assert tuple(m.GetConformer().GetAtomPosition(i)) == _xyz(order[i])
        if a.GetIsotope():
            labels.add(i)
    assert len(labels) == 4
    edges = set()
    for b in m.GetBonds():
        assert b.GetBondType() == Chem.BondType.SINGLE and not b.HasQuery()
        edges.add(tuple(sorted((order[b.GetBeginAtomIdx()], order[b.GetEndAtomIdx()]))))
    assert edges == set(_edges())
    rebuilt = Chem.Mol(m)
    Chem.RemoveStereochemistry(rebuilt)
    Chem.AssignStereochemistryFrom3D(rebuilt, replaceExistingTags=True)
    assert _frames(rebuilt) == _frames(m) == frames
    return frozenset(labels)


def _matches(query, target, stereo=True):
    return set(
        target.GetSubstructMatches(
            query, uniquify=False, useChirality=stereo, maxMatches=49
        )
    )


def _maps(m, frames):
    plain = Chem.Mol(m)
    plain.RemoveAllConformers()
    for a in plain.GetAtoms():
        a.SetIsotope(0)
    erased = Chem.Mol(plain)
    Chem.RemoveStereochemistry(erased)
    maps = _matches(erased, erased, stereo=False)
    assert len(maps) == 48
    proper = set()
    for g in maps:
        # A change of neighbor order reverses a frame exactly when odd.
        changes = {
            sign ^ _parity(tuple(g[i] for i in neighbors)) ^ frames[g[v]][1]
            for v, (neighbors, sign) in frames.items()
        }
        assert len(changes) == 1
        if changes == {0}:
            proper.add(g)
    assert len(proper) == 24 and proper == _matches(plain, plain)
    return proper, maps - proper


def _native(m):
    value, code, msg, _, _ = rdinchi.MolToInchi(m, "-W10")
    assert code == 0 and not msg and value.startswith("InChI=1S/C16H24/")
    return value


def _action(library, labels, proper, improper):
    def action(g):
        return tuple(labels.index(frozenset(g[i] for i in state)) for state in labels)

    actions = {g: action(g) for g in proper | improper}
    expected = {p + (4 + _parity(p), 5 - _parity(p)) for p in permutations(range(4))}
    assert {actions[g] for g in proper} == expected
    assert len(set(actions.values())) == 48
    for i, m in enumerate(library):
        assert any(actions[g][i] == i for g in improper)
        for j, target in enumerate(library):
            assert _matches(m, target) == {g for g in proper if actions[g][i] == j}
    return actions


def _replay(files, order):
    library = files["library"]
    frames = _frames(library[0])
    records = {
        name: [_record(m, order, frames) for m in rows] for name, rows in files.items()
    }
    labels = records["library"]
    assert [frozenset(order[i] for i in state) for state in labels] == _states()
    counts = {}
    for name, rows in records.items():
        freq = Counter(labels.index(s) for s in rows)
        counts[name] = tuple(freq[i] for i in range(6))
    assert counts == FILES
    proper, improper = _maps(library[0], frames)
    actions = _action(library, labels, proper, improper)
    inversion = tuple(order.index(i ^ 14) for i in order)
    assert inversion in improper and actions[inversion] == (0, 1, 2, 3, 5, 4)
    left, right = counts["left"], counts["right"]
    assert {g for g, p in actions.items() if tuple(right[j] for j in p) == left} == {
        inversion
    }
    ids = tuple(map(_native, library))
    assert len(set(ids)) == 2 and len(set(ids[:4])) == len(set(ids[4:])) == 1
    return {actions[g] for g in proper}, left, right, ids


def _laws(actions, left, right):
    """Average ordered iid tensors by exponent vectors and restore multiplicities."""
    for k in range(1, 8):
        l1 = l2 = differing = 0
        for word in combinations_with_replacement(range(6), k):
            a, b = (
                sum(prod(pop[g[j]] for j in word) for g in actions)
                for pop in (left, right)
            )
            if a == b:
                continue
            times = factorial(k) // prod(factorial(v) for v in Counter(word).values())
            l1 += times * abs(a - b)
            l2 += times * (a - b) ** 2
            differing += 1
            if word == (1, 2, 2, 3, 3, 3, 5):
                witness = a, b
        if k < 7:
            assert not differing
    assert differing == 48 and witness == (150, 138)
    den = len(actions) * sum(left) ** 7
    tv, squared = Fraction(l1, 2 * den), Fraction(l2, den**2)
    assert tv == Fraction(720, 117649) and squared == Fraction(720, 96889010407)
    print(f"Order 7: D1 D2^2 D3^3 T1 has averaged entries 150/{den} and 138/{den}.")
    print(f"Total variation {tv}, squared tensor distance {squared}.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-dir", type=Path)
    mode.add_argument("--read-dir", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    if args.write_dir:
        _write(args.write_dir)
    folder = args.write_dir or args.read_dir
    files = {name: _read(folder / f"{name}.sdf", sum(c)) for name, c in FILES.items()}
    result = _replay(files, IDENTITY)
    order = list(IDENTITY)
    Random(73).shuffle(order)
    shuffled = {
        name: [Chem.RenumberAtoms(m, order) for m in rows]
        for name, rows in files.items()
    }
    assert _replay(shuffled, order) == result
    print("RDKit", rdBase.rdkitVersion, "InChI", rdinchi.GetInchiVersion())
    print(
        "C12[13C]4H24: 48 unframed maps, 24 framed, two native IDs. Renumbering passed."
    )
    print(
        "Each state admits an improper map. Only inversion exchanges the populations."
    )
    actions, left, right, _ = result
    _laws(actions, left, right)


if __name__ == "__main__":
    main()
