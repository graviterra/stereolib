"""Replay the character-ring examples and check their molecular interpretation.

Pass --algebra-only for a standard-library check. With no flags, also
cross-check small rings via the general molecular comparator and read back
both 123480-atom dihedral records. Pass --dihedral-dir to test saved exports
of --example dihedral --p 2 in place of the in-memory exports.
"""

import argparse
import json
import sys
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import composite_rings as rings
from fork_correlations import mirror
from odd_correlations import krawtchouk


def registrations(word):
    """All signed trees in root-first order by explicit daughter exchanges."""
    if len(word) == 1:
        return [(1 - 2 * int(word),)]
    mid = len(word) // 2
    return [
        row
        for a in registrations(word[:mid])
        for b in registrations(word[mid:])
        for row in ((1, *a, *b), (-1, *b, *a))
    ]


def local_tests():
    for p in range(1, 5):
        n = (1 << p) - 1
        letters = "Oo" if p == 1 else "OoEe"
        data = {}
        for c in letters:
            word = rings.leaf_word(c, p)
            assert rings.leaf_word(rings.mirror([c])[0], p) == mirror(word)
            data[c] = registrations(word)
        kernels = rings._kernels(p, n)
        for a, b in product(letters, repeat=2):
            (placement,) = rings._alignments([a], [b], True)
            poly = kernels[placement.index(1)]
            distances = [
                sum(u != v for u, v in zip(data[a][0], row, strict=True))
                for row in data[b]
            ]
            for k in range(n + 1):
                total = sum(krawtchouk(n, d, k) for d in distances)
                assert total == len(distances) * (poly[k] if k < len(poly) else 0)
    print("Local kernels matched every explicit daughter exchange average for p=1..4")


def examples():
    assert rings._distance(10**5000 + 1, 3) == "1" + "0" * 4999 + "1/3"
    for p in range(1, 8):
        targets = {"cyclic": 4 * p - 1, "four": 4 * p, "eight": 8 * p}
        if p > 1:
            targets["dihedral"] = 8 * p - (5 if p % 2 else 1)
        if p % 2:
            targets["seven"] = 7 * p
        for name, expected in targets.items():
            x, y, cyclic = rings.example(name, p)
            result = rings.compare(x, y, p=p, cyclic=cyclic)
            assert not result["equivalent"] and result["first_difference"] == expected
            energy = result["squared_distances"][expected]
            if name == "dihedral" and p == 2:
                assert energy == "17556123458964909824409600000"
            print(
                name,
                "p",
                p,
                "sites",
                result["sites"],
                "order",
                expected,
                "energy",
                energy,
            )
    for data, other, p in (
        ([], None, 1),
        (["O", ""], None, 1),
        (["E"], None, 1),
        (["OO", "O"], None, 3),
        (["O"], ["Oo"], 3),
        (["z"], None, 2),
        (["O"], None, 0),
    ):
        try:
            rings.compare(data, other, p=p)
        except ValueError:
            continue
        raise AssertionError("accepted malformed input")


def molecular_tests():
    import registration_kernel

    def check(x, y, p, cyclic):
        kwargs = {"p": p, "cyclic": cyclic}
        result = rings.compare(x, y, **kwargs)
        left = rings.ring_smiles(x, **kwargs)
        right = None if y is None else rings.ring_smiles(y, **kwargs)
        graph = registration_kernel.compare(left, right, stated=True)
        n, m = len(x), len(x[0])
        # CH2 hydrogens and, for the cyclic case, CF2 fluorines permute
        # independently without changing a configured site.
        inert = 1 << (n * (1 + int(cyclic)))
        internal = 1 << (n * m * ((1 << (p - 1)) - 1))
        assert graph["unsigned_maps"] == inert * internal * result["outer_maps"]
        assert graph["matching_maps"] == inert * result["matching_outer_maps"]
        for key in ("sites", "first_difference", "equivalent"):
            assert result[key] == graph[key]
        for k, v in graph["squared_distances"].items():
            assert result["squared_distances"][k] == v

    rng = Random(4484)
    count = 0
    for p in range(1, 5):
        x, y, cyclic = rings.example("cyclic", p)
        check(x, y, p, cyclic)
        count += 1
        for cyclic in (False, True):
            for n, m in ((3, 1), (4, 2), (5, 3)):
                alphabet = "Oo" if p == 1 else "OoEe"
                a, b = [
                    ["".join(rng.choices(alphabet, k=m)) for _ in range(n)]
                    for _ in range(2)
                ]
                for other in (None, b, a[1:] + a[:1], [v[::-1] for v in reversed(a)]):
                    check(a, other, p, cyclic)
                    count += 1
    print("General graph comparisons", count)


def read_dihedral(text):
    """Recover p=2 character words from actual tags and neighbouring atoms."""
    from rdkit import Chem

    mol = Chem.MolFromSmiles(text, sanitize=False)
    Chem.SanitizeMol(mol)
    assert mol.GetNumAtoms() == mol.GetNumBonds() == 123480
    assert len(Chem.GetMolFrags(mol)) == 1
    cycle = [a for a in mol.GetAtoms() if a.IsInRing()]
    assert len(cycle) == 2520 * 7
    assert sum(bool(a.GetChiralTag()) for a in mol.GetAtoms()) == 45360

    def daughters(parent, site):
        tag = site.GetChiralTag()
        assert tag in (
            Chem.ChiralType.CHI_TETRAHEDRAL_CW,
            Chem.ChiralType.CHI_TETRAHEDRAL_CCW,
        )
        assert site.GetAtomicNum() == 6 and site.GetTotalNumHs() == 1
        prev, first, second = site.GetNeighbors()
        assert prev.GetIdx() == parent.GetIdx()
        if tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW:
            return second, first
        return first, second

    words = {"00": "O", "11": "o", "01": "E", "10": "e"}
    leaves = {(9, 17): "0", (17, 9): "1"}
    result = []
    for i, atom in enumerate(cycle):
        assert atom.GetAtomicNum() == 6
        assert mol.GetBondBetweenAtoms(cycle[i - 1].GetIdx(), atom.GetIdx())
        if i % 7 == 0:
            assert atom.GetTotalNumHs() == 2
            result.append("")
            continue
        (root,) = (v for v in atom.GetNeighbors() if not v.IsInRing())
        word = "".join(
            leaves[tuple(x.GetAtomicNum() for x in daughters(root, leaf))]
            for leaf in daughters(atom, root)
        )
        result[-1] += words[word]
    return result


def large(folder):
    left, _, cyclic = rings.example("dihedral", 2)
    for label, cells in (("left", left), ("right", rings.mirror(left))):
        text = rings.ring_smiles(cells, p=2, cyclic=cyclic)
        if folder:
            assert json.loads((folder / f"{label}.json").read_text()) == cells
            assert (folder / f"{label}.smi").read_text().strip() == text
        assert read_dihedral(text) == cells
        print(label, "123480 heavy atoms, 45360 stated tags, 15120 recovered trees")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--algebra-only", action="store_true")
    mode.add_argument("--dihedral-dir", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    local_tests()
    examples()
    if not args.algebra_only:
        from rdkit import rdBase

        print("RDKit", rdBase.rdkitVersion)
        molecular_tests()
        large(args.dihedral_dir)
