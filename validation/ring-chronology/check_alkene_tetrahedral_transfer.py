"""Compare fresh Rule 1a arm orders before and after dimethyl saturation.

Uses only RDKit and Python's standard library. Sphere I contains the ligand
atom. Missing descendants have atomic number zero. The RDKit tetrahedral
controls infer the selected pair's order from R/S only if the other five
pairwise comparisons are decided by the root atom and its immediate children.
"""

from collections import Counter
from itertools import combinations, product, zip_longest
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def molecule(ring, left, right, decorations=()):
    """Pendant trees give each new carbon's parent index, with -1 for the anchor."""
    graph = Chem.RWMol()
    for _ in range(ring):
        graph.AddAtom(Chem.Atom(6))
    for i in range(ring):
        graph.AddBond(
            i, (i + 1) % ring, Chem.BondType.DOUBLE if i == 0 else Chem.BondType.SINGLE
        )
    arms = []
    for anchor, tree in [(0, left), (1, right), *decorations]:
        nodes = []
        for parent in tree:
            atom = graph.AddAtom(Chem.Atom(6))
            graph.AddBond(
                anchor if parent == -1 else nodes[parent], atom, Chem.BondType.SINGLE
            )
            nodes.append(atom)
        if anchor < 2:
            arms.append(nodes[0] if nodes else None)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    return mol, arms


def saturated(mol, ethyl=False):
    graph = Chem.RWMol(mol)
    graph.GetBondWithIdx(0).SetBondType(Chem.BondType.SINGLE)
    for end in range(2):
        tip = graph.AddAtom(Chem.Atom(6))
        graph.AddBond(end, tip, Chem.BondType.SINGLE)
        if ethyl:
            graph.AddBond(tip, graph.AddAtom(Chem.Atom(6)), Chem.BondType.SINGLE)
    out = graph.GetMol()
    Chem.SanitizeMol(out)
    return out


def rows(mol, end, arm):
    # Children sort by their full sphere keys. Base-four addresses keep parent
    # groups together. An absent slot is lower than any positive atomic number.
    def visit(atom, path, terminal=False):
        z = mol.GetAtomWithIdx(atom).GetAtomicNum()
        children = []
        if not terminal:
            parent = path[-1]
            for edge in mol.GetAtomWithIdx(atom).GetBonds():
                child = edge.GetOtherAtomIdx(atom)
                if child != parent:
                    children.append(visit(child, (*path, atom), child in path))
                if edge.GetBondType() == Chem.BondType.DOUBLE:
                    children.append(visit(child, (*path, atom), True))
        children.sort(reverse=True)
        result = [((0, z),)]
        for depth, group in enumerate(zip_longest(*children, fillvalue=())):
            width = 4**depth
            result.append(
                tuple(
                    (pos - slot * width, value)
                    for slot, row in enumerate(group)
                    for pos, value in row
                )
            )
        return tuple(result)

    return visit(arm, (end,))


def difference(a, b):
    for depth, (x, y) in enumerate(zip_longest(a, b, fillvalue=()), 1):
        if x != y:
            return (1 if x > y else -1), depth
    return 0, None


def tetrahedral_order(mol, end, ring_arm, outer_arm):
    atom = mol.GetAtomWithIdx(end)
    ids = [n.GetIdx() for n in atom.GetNeighbors()]

    def short(i):
        a = mol.GetAtomWithIdx(i)
        return a.GetAtomicNum(), sorted(
            (n.GetAtomicNum() for n in a.GetNeighbors() if n.GetIdx() != end),
            reverse=True,
        )

    known = {}
    for i, j in combinations(ids, 2):
        if {i, j} == {ring_arm, outer_arm}:
            continue
        x, y = short(i), short(j)
        if x == y:
            return None
        known[i, j] = 1 if x > y else -1
    probe = Chem.Mol(mol)
    probe.GetAtomWithIdx(end).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CW)
    rdCIPLabeler.AssignCIPLabels(probe)
    center = probe.GetAtomWithIdx(end)
    descriptor = center.GetProp("_CIPCode") if center.HasProp("_CIPCode") else None
    if descriptor not in {"R", "S"}:
        raise AssertionError(("missing tetrahedral descriptor", descriptor))
    inversions = sum(value < 0 for value in known.values())
    # Add the unresolved pair as if ring outranked pendant.
    inversions += ids.index(ring_arm) > ids.index(outer_arm)
    return 1 if descriptor == ("S" if inversions % 2 else "R") else -1


def stem(n):
    return list(range(-1, n - 1))


def fork(r, degrees):
    p = stem(r - 1)
    children = []
    for _ in degrees:
        children.append(len(p))
        p.append(r - 2)
    for child, degree in zip(children, degrees):
        p.extend([child] * degree)
    return p


def grow(random, n):
    if not n:
        return []
    parents, available = [-1], [0]
    for i in range(1, n):
        p = random.choice(available)
        parents.append(p)
        if parents.count(p) == 3:
            available.remove(p)
        available.append(i)
    return parents


def cases():
    # Match all three children at the return sphere for the substituted far end.
    # With H at the far end the corresponding methine pendant has two children.
    for r in (3, 5, 8, 10):
        for degrees in product(range(4), repeat=3):
            for far in range(4):
                yield "fork", r, fork(r, degrees), [-1] + [0] * far, []
        for degrees in product(range(4), repeat=2):
            yield "far-H", r, fork(r, degrees), [], []
    rng = Random(682931)
    # Duplicate each off-path branch in the pendant to force a tie even on a
    # decorated ring. At the return replace both terminal copies with methyls.
    # Reflect half the cases so both endpoint IDs have these long tied prefixes.
    for k in range(128):
        r = rng.randrange(3, 15)
        near = stem(r - 1)
        decorations = []
        for _ in range(rng.randrange(1, 2 * (r - 2) + 1)):
            eligible = [
                i for i in range(2, r) if sum(a == i for a, _ in decorations) < 2
            ]
            anchor = rng.choice(eligible)
            branch = grow(rng, rng.randrange(1, 11))
            decorations.append((anchor, branch))
            start = len(near)
            near.extend(r - 1 - anchor if p == -1 else start + p for p in branch)
        far = grow(rng, rng.randrange(9))
        start = len(near)
        near.extend(r - 2 if p == -1 else start + p for p in far)
        near.extend([r - 2, r - 2])
        if k % 2:
            yield (
                "matched-decorated",
                r,
                far,
                near,
                [((1 - a) % r, t) for a, t in decorations],
            )
        else:
            yield "matched-decorated", r, near, far, decorations
    for _ in range(512):
        r = rng.randrange(3, 15)
        decorations = [
            (i, grow(rng, rng.randrange(1, 7)))
            for i in range(2, r)
            for _ in range(2)
            if rng.random() < 0.22
        ]
        yield (
            "random",
            r,
            grow(rng, rng.randrange(16)),
            grow(rng, rng.randrange(16)),
            decorations,
        )


def endpoint(mol, end, ring, arms):
    outer = arms[end]
    if outer is None:
        outer = next(
            a.GetIdx()
            for a in mol.GetAtomWithIdx(end).GetNeighbors()
            if a.GetAtomicNum() == 1
        )
    return (ring - 1 if end == 0 else 2), outer


def main():
    kinds, wins, tetra = Counter(), Counter(), Counter()
    late = 0
    for kind, r, left, right, decorations in cases():
        alkene, arms = molecule(r, left, right, decorations)
        old, new = Chem.AddHs(alkene), Chem.AddHs(saturated(alkene))
        kinds[kind] += 1
        for end in (0, 1):
            comparisons = []
            for mol in (old, new):
                ring, pendant = endpoint(mol, end, r, arms)
                comparisons.append(
                    difference(rows(mol, end, ring), rows(mol, end, pendant))
                )
            if comparisons[0] != comparisons[1]:
                raise AssertionError(
                    (kind, r, left, right, decorations, end, comparisons)
                )
            sign, depth = comparisons[0]
            wins[sign] += 1
            late += depth == r + 1
            if (
                kind == "matched-decorated"
                and len((left, right)[end]) > len((right, left)[end])
                and (sign, depth) != (-1, r + 1)
            ):
                raise AssertionError(("matched return", r, end, sign, depth))
            inferred = tetrahedral_order(new, end, ring, pendant)
            if inferred is not None:
                if inferred != sign:
                    raise AssertionError(
                        ("R/S", kind, r, left, right, end, inferred, sign)
                    )
                tetra[sign] += 1
    # A cyclopropene with a 2-methylpropyl pendant and H opposite. At sphere IV
    # ethyl's CHH outranks a methyl's HHH, reversing the alkene comparison.
    alkene, arms = molecule(3, fork(3, (0, 0)), [])
    orders = []
    for mol in (alkene, saturated(alkene), saturated(alkene, True)):
        expanded = Chem.AddHs(mol)
        orders.append(difference(rows(expanded, 0, 2), rows(expanded, 0, arms[0])))
    if orders != [(-1, 4), (-1, 4), (1, 4)]:
        raise AssertionError(("ethyl control", orders))
    print(
        f"RDKit {rdBase.rdkitVersion}; molecules {dict(kinds)}; end orders {dict(wins)}; "
        f"first differences at ring size + 1: {late}; R/S controls {dict(tetra)}; ethyl {orders}"
    )


if __name__ == "__main__":
    main()
