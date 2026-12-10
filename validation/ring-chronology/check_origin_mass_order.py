"""Independently test delayed constitutional origin codes and isotope readback.

A node is H, a terminal carbon duplicate carrying an origin rank, or a genuine
carbon carrying an isotope and three children. The arbitrary labelled trees
stress the comparison; they need not come from a common molecular graph.
Run with tools/ on PYTHONPATH and RDKit installed.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations_with_replacement, product
from random import Random

from rdkit import Chem

from check_origin_gadget_order import hand, reporter_arms_match
from polycyclic_alkene_priority import _compare


@dataclass(frozen=True)
class Node:
    kind: str
    value: int = 0
    children: tuple = ()


H = Node('H')
MASS_OFFSET = {12: -1, 0: 0, 13: 1, 14: 2}
SILICON_ISOTOPE = {12: 28, 0: 0, 13: 29, 14: 30}


def carbon(*children, isotope=0):
    assert len(children) == 3
    return Node('C', isotope, children)


def height(node):
    return 1 + max((height(child) for child in node.children), default=0)


def direct(pair):
    """Compare the source in rule order with its parent-grouped sphere reader."""
    labels, origins, masses, edges = [], [], [], []

    def include(node):
        children = tuple(include(child) for child in node.children)
        idx = len(labels)
        labels.append(1 if node.kind == 'H' else 6)
        origins.append(node.value if node.kind == 'duplicate' else 0)
        masses.append(MASS_OFFSET[node.value] if node.kind == 'C' else 0)
        edges.append(children)
        return idx

    roots = tuple(include(t) for t in pair)
    return _compare(labels, origins, edges, roots, max(map(height, pair)), masses)[:2]


def reporter(pair):
    """Render directly from source trees using uniform binary scaffolds and delay."""
    mol = Chem.RWMol()
    mol.AddAtom(Chem.Atom(6))
    delay = max(map(height, pair)) + 1

    def largest_rank(node):
        if node.kind == 'duplicate':
            return node.value
        return max((largest_rank(c) for c in node.children), default=0)

    largest = max(1, *map(largest_rank, pair))
    leaf_count = 1 << (largest - 1).bit_length()

    def attach(parent, z, isotope=0):
        atom = Chem.Atom(z)
        atom.SetIsotope(isotope)
        idx = mol.AddAtom(atom)
        mol.AddBond(parent, idx, Chem.BondType.SINGLE)
        return idx

    def code(parent, size, count):
        if size == 1:
            attach(parent, 14 if count else 6)
            return
        idx = attach(parent, 6)
        half = size // 2
        code(idx, half, min(count, half))
        code(idx, half, max(count - half, 0))

    def arm(parent, node):
        isotope = SILICON_ISOTOPE[node.value] if node.kind == 'C' else 0
        idx = attach(parent, 9 if node.kind == 'H' else 14, isotope)
        if node.kind == 'duplicate':
            for _ in range(delay):
                idx = attach(idx, 6)
            code(idx, leaf_count, node.value)
        for child in node.children:
            arm(idx, child)

    attach(0, 35)
    attach(0, 1)
    for t in pair:
        arm(0, t)
    result = mol.GetMol()
    Chem.SanitizeMol(result)
    return result


def mixed(node):
    children = node.children
    has_ring = any(c.kind == 'duplicate' and c.value for c in children)
    has_isotope = any(c.kind == 'C' and c.value for c in children)
    return (has_ring and has_isotope) or any(mixed(c) for c in children)


def check(pair, counts):
    stage, sign = direct(pair)
    probe = reporter(pair)
    same = reporter_arms_match(probe)
    assert same == (sign == 0), (pair, stage, sign, same)
    if sign:
        actual = hand(probe, True), hand(probe, False)
        assert actual == (('R', 'S') if sign > 0 else ('S', 'R')), (pair, stage, sign, actual)
    counts[(stage or 'tie', any(mixed(t) for t in pair), sign)] += 1
    return stage, sign


def row_audit():
    # Paired parents retain the same number r of positive duplicate children.
    # Source shallow sorting sets those neutral entries first. Reporter sorting
    # puts them in their ordinary place among the other neutral mass entries.
    rows = 0
    for rings in range(4):
        tails = list(combinations_with_replacement((-1, 0, 1, 2), 3 - rings))
        for a, b in product(tails, repeat=2):
            x = (0,) * rings + tuple(reversed(a))
            y = (0,) * rings + tuple(reversed(b))
            xx, yy = sorted(x, reverse=True), sorted(y, reverse=True)
            assert ((x > y) - (x < y)) == ((xx > yy) - (xx < yy))
            rows += 1
    return rows


def template(depth, rng):
    if depth == 0 or rng.random() < 0.25:
        return H if rng.random() < 0.5 else Node('duplicate', rng.randrange(5))
    return carbon(*(template(depth - 1, rng) for _ in range(3)))


def decorate(node, rng, change_origins=False, depth=1):
    if node.kind == 'duplicate' and change_origins:
        return Node('duplicate', rng.randrange(5))
    if node.kind != 'C':
        return node
    kids = [decorate(child, rng, change_origins, depth + 1) for child in node.children]
    rng.shuffle(kids)
    isotope = rng.choice((0, 0, 12, 13, 14)) if depth > 1 else 0
    return carbon(*kids, isotope=isotope)


def run():
    counts = Counter()

    def marked_pair(big, small):
        # Both isotope carriers share the parent of a positive ring duplicate.
        major = carbon(carbon(H, H, H), H, H, isotope=big)
        minor = carbon(H, H, H, isotope=small)
        return carbon(Node('duplicate', 1), major, minor)

    # Identical isotope counts in the first pair force the deep sibling sort.
    for hi, lo, swapped in ((13, 12, True), (14, 13, True), (0, 12, False)):
        a = marked_pair(hi, lo)
        b = marked_pair(lo, hi if swapped else lo)
        assert check((a, b), counts) == ('Centres-2', 1)
        assert check((b, a), counts) == ('Centres-2', -1)

    rng = Random(31712)
    for j in range(220):
        shape = template(1 + j % 3, rng)
        left = decorate(shape, rng)
        other = template(1 + j % 2, rng) if j % 5 == 0 else shape
        right = decorate(other, rng, change_origins=(j % 5 == 1))
        check((left, right), counts)

    print(f'{row_audit()} pairs of signed three-child mass rows')
    by_stage = Counter()
    for (stage, is_mixed, sign), n in counts.items():
        by_stage[stage] += n
    print(f'{sum(counts.values())} abstract pairs; stage counts {dict(sorted(by_stage.items()))}')
    print('Mixed-row mass decisions, left/right wins:',
          counts['Centres-2', True, 1], counts['Centres-2', True, -1])
    print('All strict reporters read in both parities; all ties have an exact isotope-preserving exchange.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
