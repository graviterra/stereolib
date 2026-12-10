"""Compare abstract hydrocarbon occurrence trees directly and through real isotope reporters.

A terminal carbon is a duplicate with three phantom daughters. Its integer mark is the
closure span, or zero for a multiple-bond duplicate. Trees in this stress test need not
come from one physical molecular graph. Run with tools/ on PYTHONPATH and RDKit installed.
"""
from collections import Counter, deque
from functools import cache, cmp_to_key
from random import Random

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_rule1a_reporter import _origin_probe


# The source tree uses H, an integer duplicate label, or three children of a real C.
def source_order(left, right):
    def local(node, stage):
        if stage == 0:
            return 1 if node == 'H' else 6
        return node if isinstance(node, int) else 0

    @cache
    def compare(a, b, stage):
        def sign(x, y):
            return (x > y) - (x < y)

        def shallow(x, y):
            for rule in range(stage + 1):
                diff = sign(local(x, rule), local(y, rule))
                if diff:
                    return diff
            return 0

        def deep(x, y):
            for rule in range(stage + 1):
                diff = compare(x, y, rule)
                if diff:
                    return diff
            return 0

        start = sign(local(a, stage), local(b, stage))
        if start:
            return start
        pairs = deque([(a, b)])
        while pairs:
            x, y = pairs.popleft()
            xc = x if isinstance(x, tuple) else ()
            yc = y if isinstance(y, tuple) else ()
            for order in (shallow, deep):
                xs = sorted(xc, key=cmp_to_key(order), reverse=True)
                ys = sorted(yc, key=cmp_to_key(order), reverse=True)
                for xx, yy in zip(xs, ys):
                    d = sign(local(xx, stage), local(yy, stage))
                    if d:
                        return d
                d = sign(len(xs), len(ys))
                if d:
                    return d
            pairs.extend(zip(xs, ys))
        return 0

    assert compare(left, right, 0) == 0
    return compare(left, right, 1)


def base_molecule(pair):
    rw = Chem.RWMol()
    rw.AddAtom(Chem.Atom(6))
    duplicates = {}

    def attach(parent, z):
        idx = rw.AddAtom(Chem.Atom(z))
        rw.AddBond(parent, idx, Chem.BondType.SINGLE)
        return idx

    def arm(node, parent, sphere):
        idx = attach(parent, 9 if node == 'H' else 14)
        if isinstance(node, int):
            duplicates[idx] = (sphere, node)
        elif isinstance(node, tuple):
            for child in node:
                arm(child, idx, sphere + 1)

    attach(0, 35)
    attach(0, 1)
    for tree in pair:
        arm(tree, 0, 1)
    mol = rw.GetMol()
    Chem.SanitizeMol(mol)
    return mol, duplicates


def mask(node, cutoff, sphere=1):
    if isinstance(node, tuple):
        return tuple(mask(kid, cutoff, sphere + 1) for kid in node)
    return 0 if isinstance(node, int) and sphere > cutoff else node


def hand(mol, clockwise):
    copy = Chem.Mol(mol)
    root = copy.GetAtomWithIdx(0)
    root.SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CW if clockwise
                      else Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
    rdCIPLabeler.AssignCIPLabels(copy, atomsToLabel=[0])
    return root.GetProp('_CIPCode') if root.HasProp('_CIPCode') else None


def reporter_arms_match(mol):
    """Exact rooted tree isomorphism on the exported constitution and isotope labels."""
    def subtree(atom, previous):
        child_types = sorted(subtree(other, atom.GetIdx()) for other in atom.GetNeighbors()
                             if other.GetIdx() != previous)
        return atom.GetAtomicNum(), atom.GetIsotope(), tuple(child_types)

    assert mol.GetNumBonds() == mol.GetNumAtoms() - 1
    a, b = tuple(mol.GetAtomWithIdx(0).GetNeighbors())[2:]
    return subtree(a, 0) == subtree(b, 0)


def check(pair):
    mol, duplicates = base_molecule(pair)
    counts = Counter()
    for cutoff in sorted({1, *(sphere for sphere, span in duplicates.values() if span)}):
        expect = source_order(*(mask(node, cutoff) for node in pair))
        report = _origin_probe(mol, duplicates, cutoff, 100_000)
        exact_tie = reporter_arms_match(report)
        assert exact_tie == (expect == 0), (cutoff, expect, pair)
        # Exhausting all stereochemical rules of a large symmetric tree can take
        # minutes. The explicit isotope-preserving arm exchange already certifies
        # both parities there. Directly replay every strict result and small tie.
        if exact_tie and report.GetNumAtoms() > 100:
            counts['exchange'] += 1
            continue
        observed = hand(report, True), hand(report, False)
        assert observed == {1: ('R', 'S'), 0: (None, None), -1: ('S', 'R')}[expect], (
            cutoff, expect, observed, pair)
        counts['two_parities'] += 1
    return counts


def stem(node, length):
    for _ in range(length):
        node = (node, 'H', 'H')
    return node


def template(rng, depth):
    if not depth or rng.random() < 0.30:
        return 0 if rng.random() < 0.70 else 'H'
    return tuple(template(rng, depth - 1) for _ in range(3))


def decorate(node, rng, sphere=1):
    if isinstance(node, tuple):
        kids = [decorate(kid, rng, sphere + 1) for kid in node]
        rng.shuffle(kids)
        return tuple(kids)
    if node == 'H' or sphere < 3 or rng.random() < 0.30:
        return node
    return rng.randint(3, sphere)


def shuffle(node, rng):
    if not isinstance(node, tuple):
        return node
    kids = [shuffle(child, rng) for child in node]
    rng.shuffle(kids)
    return tuple(kids)


def run():
    # Both parents have a duplicate. The (C,C,H) parent precedes (C,H,H).
    # Only the second parent has the highest span. Thresholding at that span
    # loses the first-parent decision at 4 vs 3.
    def crossing(first, second):
        return stem(((first, 0, 'H'), (second, 'H', 'H'), 'H'), 3)
    full = crossing(4, 0), crossing(3, 5)
    top_only = crossing(0, 0), crossing(0, 5)
    assert source_order(*full) == 1 and source_order(*top_only) == -1
    total = check(full) + check(top_only)
    # Adjacent groups each carry distinct combinations; internal orders and
    # mark multiplicity matter despite equal pooled counts across the arms.
    groups = ((7, 5, 3), (6, 4, 0), (7, 3, 0))
    regrouped = ((7, 4, 3), (6, 5, 0), (7, 3, 0))
    total += check((stem(groups, 5), stem(regrouped, 5)))
    rng = Random(219777)
    for j in range(180):
        shape = stem(template(rng, 1 + j % 4), 3 + j % 3)
        left = decorate(shape, rng)
        right = shuffle(left, rng) if j % 4 == 0 else decorate(shape, rng)
        total += check((left, right))
    print(f'183 abstract pairs, {sum(total.values())} cutoff comparisons, '
          f'{total["two_parities"]} direct R/S or tied readings in both parities, '
          f'{total["exchange"]} larger ties by exact reporter-arm exchange')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
