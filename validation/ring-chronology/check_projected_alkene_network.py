"""Check edge-on alkene cut criteria and perceive a fixed-projection triene in RDKit.

Run under Python with RDKit. Optional --sdf PATH exports the twenty anchored
coordinate records. Their three CIP letters are in labelled ring order.
"""

import argparse
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import cos, dist, isclose, pi, radians, sin, sqrt
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolTransforms


sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from projected_alkene_words import infer


def cycle_space(edges, n):
    """Enumerate the even-degree subgraphs, including every simple cycle."""
    vertex_stars = [
        sum(1 << i for i, edge in enumerate(edges) if vertex in edge)
        for vertex in range(n)
    ]
    return [
        mask for mask in range(1, 1 << len(edges))
        if all((mask & star).bit_count() % 2 == 0 for star in vertex_stars)
    ]


def cuts(edges, n):
    """Enumerate all vertex bipartitions (vertex zero fixes the complement)."""
    return {
        sum(1 << i for i, (u, v) in enumerate(edges) if sides[u] != sides[v])
        for rest in product((0, 1), repeat=n - 1)
        for sides in [(0, *rest)]
    }


def integrated_words(edges, increments, n):
    """Integrate 0 or +/- the full E rise on forest edges; measure each chord."""
    visited = set()
    forest = []
    for root in range(n):
        if root in visited:
            continue
        visited.add(root)
        queue = [root]
        while queue:
            u = queue.pop()
            for (a, b), step in zip(edges, increments):
                if u != a and u != b:
                    continue
                v = b if u == a else a
                if v not in visited:
                    visited.add(v)
                    forest.append((u, v, step))
                    queue.append(v)
    words = set()
    for signs in product((-1, 0, 1), repeat=len(forest)):
        depths = [0] * n
        for (u, v, step), sign in zip(forest, signs):
            depths[v] = depths[u] + sign * step
        mask = 0
        for i, ((u, v), step) in enumerate(zip(edges, increments)):
            rise = abs(depths[u] - depths[v])
            if rise == step:
                mask |= 1 << i
            elif rise != 0:
                break
        else:
            words.add(mask)
    return words


def check_small_graphs():
    graphs = words = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for present in product((False, True), repeat=len(pairs)):
            edges = [edge for edge, keep in zip(pairs, present) if keep]
            bonds = cuts(edges, n)
            cycles = cycle_space(edges, n)
            all_words = range(1 << len(edges))
            assert bonds == {
                w for w in all_words if all((w & c).bit_count() % 2 == 0 for c in cycles)
            }
            for classes in product((0, 1), repeat=len(edges)):
                supports = [sum(1 << i for i, c in enumerate(classes) if c == k)
                            for k in (0, 1)]
                expected = {w for w in all_words if all((w & s) in bonds for s in supports)}
                # Scalar integer encoding of the normalized rises 1 and sqrt(2).
                # Each fundamental-cycle sum has <= n terms. For |a|,|b| <= n,
                # a+(n+1)b = 0 iff a=b=0 iff a+b sqrt(2)=0.
                steps = [1 if k == 0 else n + 1 for k in classes]
                got = integrated_words(edges, steps, n)
                assert got == expected, (edges, classes, got, expected)
                graphs += 1
                words += len(all_words)
    assert (graphs, words) == (760, 15756)
    # Dependence permits cancellation across classes, e.g. 1+1=2.
    triangle = [(0, 1), (1, 2), (0, 2)]
    assert 0b111 in integrated_words(triangle, (1, 1, 2), 3)
    print(f"{graphs} labelled graphs with depth classes, {words} complete words checked")


def check_partial_graph(n, edges, classes):
    steps = [1 if c == 0 else n + 1 for c in classes]
    words = integrated_words(edges, steps, n)
    rows = [(u, v, str(c)) for (u, v), c in zip(edges, classes)]
    count = 0
    for readings in product(("?", "E", "Z"), repeat=len(rows)):
        remaining = [
            w for w in words if all(
                r == "?" or (r == "E") == bool(w & (1 << i)) for i, r in enumerate(readings)
            )
        ]
        result = infer(n, [(*row, r) for row, r in zip(rows, readings)])
        case = (n, rows, readings, result)
        assert result["feasible"] == bool(remaining), case
        if remaining:
            assert 2 ** result["log2_completions"] == len(remaining), case
            for i, reported in enumerate(result["letters"]):
                choices = {"E" if w & (1 << i) else "Z" for w in remaining}
                assert reported == (choices.pop() if len(choices) == 1 else "?"), case
            assert len(result["letters"]) == len(edges), case
        count += 1
    return count


def check_partial_words():
    count = check_partial_graph(0, [], [])
    pairs = list(combinations_with_replacement(range(3), 2))
    for size in range(4):
        for edges in combinations_with_replacement(pairs, size):
            for classes in product((0, 1), repeat=size):
                count += check_partial_graph(3, edges, classes)
    count += check_partial_graph(5, [(0, 1), (1, 2), (2, 3), (0, 3), (3, 4), (0, 4)],
                                (0, 1, 0, 1, 1, 1))
    print(f"{count} partially observed words checked against scalar integration")


DOUBLE_STARTS = (1, 5, 9)
H = 3 * sqrt(3) / 4


def triene_projection():
    """Walk each equiangular hexagon side; split the three long sides at A,B."""
    xy = []
    x = y = 0.0
    for side in range(6):
        angle = side * pi / 3
        for length in ((0.75, 1.34, 0.75) if side % 2 == 0 else (1.5,)):
            xy.append((x, y))
            x += length * cos(angle)
            y += length * sin(angle)
    assert dist((x, y), (0, 0)) < 1e-12
    return xy


def triene_graph():
    mol = Chem.RWMol()
    for _ in range(12):
        mol.AddAtom(Chem.Atom(6))
    for i in range(12):
        order = Chem.BondType.DOUBLE if i in DOUBLE_STARTS else Chem.BondType.SINGLE
        mol.AddBond(i, (i + 1) % 12, order)
    Chem.SanitizeMol(mol)
    return mol.GetMol()


def check_triene(sdf_path):
    graph = triene_graph()
    xy = triene_projection()
    writer = Chem.SDWriter(str(sdf_path)) if sdf_path else None
    counts = Counter()
    anchored = set()
    try:
        for signs in product((-1, 1), repeat=6):
            if sum(signs) != 0:
                continue
            level = 0
            levels = []
            for i in range(12):
                levels.append(level)
                if i % 2 == 0:
                    level += signs[i // 2]
            assert level == 0 and levels[0] == 0
            anchored.add(tuple(levels))
            mol = Chem.Mol(graph)
            conf = Chem.Conformer(12)
            conf.Set3D(True)
            for i, ((x, y), k) in enumerate(zip(xy, levels)):
                conf.SetAtomPosition(i, (x, y, k * H))
            mol.AddConformer(conf)
            for i in range(12):
                j, k = (i + 1) % 12, (i - 1) % 12
                pos = conf.GetAtomPosition(i)
                assert (pos.x, pos.y) == xy[i]
                length = rdMolTransforms.GetBondLength(conf, i, j)
                assert isclose(length, 1.34 if i in DOUBLE_STARTS else 1.5)
                angle = rdMolTransforms.GetAngleDeg(conf, k, i, j)
                assert isclose(cos(radians(angle)), -0.5 if i % 4 in (1, 2) else -0.25)
            letters = []
            for a in DOUBLE_STARTS:
                phi = rdMolTransforms.GetDihedralDeg(conf, a - 1, a, a + 1, a + 2)
                opposite = signs[(a - 1) // 2] == signs[(a + 1) // 2]
                assert isclose(abs(phi), 180.0 if opposite else 0.0, abs_tol=1e-8)
                letters.append("E" if opposite else "Z")
            expected = "".join(letters)
            Chem.AssignStereochemistryFrom3D(mol)
            rdCIPLabeler.AssignCIPLabels(mol)
            word = "".join(mol.GetBondBetweenAtoms(i, i + 1).GetProp("_CIPCode")
                           for i in DOUBLE_STARTS)
            assert word == expected, (levels, word, expected)
            counts[word] += 1
            if writer:
                mol.SetProp("_Name", f"cyclododeca-1,5,9-triene lift {len(anchored):02}")
                mol.SetProp("CIP_word", word)
                mol.SetProp("anchored_height_units", " ".join(map(str, levels)))
                writer.write(mol)
    finally:
        if writer:
            writer.close()
    assert len(anchored) == 20
    assert counts == {"ZZZ": 8, "ZEE": 4, "EZE": 4, "EEZ": 4}, counts
    print(f"RDKit {rdBase.rdkitVersion}, 20 anchored triene lifts: {dict(sorted(counts.items()))}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This validation requires Python assertions. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdf", type=Path, help="write all 20 labelled triene conformers")
    args = parser.parse_args()
    check_small_graphs()
    check_partial_words()
    check_triene(args.sdf)
