#!/usr/bin/env python3
"""Verify a single occurrence-level arm trace and its focus for C/O/S monocycles."""

import csv
import sys
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
from random import Random

from check_halocycloalkane_priority import letters
from rdkit import Chem

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from heterocycle_ring_recovery import _sites, assignments, read_ring_frame
from one_arm_ring_certificate import compile_arm, decode, encode, stereo_key
from ring_cip_inverse_count import C, W


def word(h):
    return "".join("." if b is None else str(int(b)) for b in h)


def molecular_arm(sites, hands, focus):
    """Unroll the cycle independently as a tree with two carbon/phantom termini.

    RDKit then computes ordinary tetrahedral assignments at the actual positive
    donor occurrences; local neighbour order is transported explicitly.
    """
    n = len(sites)
    mol = Chem.RWMol()

    def atom(z):
        return mol.AddAtom(Chem.Atom(z))

    def bond(i, j):
        mol.AddBond(i, j, Chem.BondType.SINGLE)

    def pendant(parent, t):
        if type(t) is int:
            bond(parent, j := atom(t))
            return j
        j = atom(8 if len(t) == 1 else 6)
        bond(parent, j)
        for sub in t:
            pendant(j, sub)
        return j

    path = {}
    for t in range(-n, n + 1):
        site = sites[(focus + t) % n]
        z = 6 if abs(t) == n or type(site) is not int else site
        path[t] = atom(z)
        if t > -n:
            bond(path[t - 1], path[t])
    for t in (-n, n):
        for _ in range(3):
            bond(path[t], atom(0))
    for t in range(1 - n, n):
        j = (focus + t) % n
        if type(sites[j]) is int:
            continue
        side = [pendant(path[t], sub) for sub in sites[j]]
        if hands[j] is None:
            continue
        cur = mol.GetAtomWithIdx(path[t])
        frame = [path[t - 1], path[t + 1], *side]
        perm = [frame.index(v.GetIdx()) for v in cur.GetNeighbors()]
        odd = sum(a > b for a, b in combinations(perm, 2)) % 2
        cur.SetChiralTag(
            Chem.ChiralType.CHI_TETRAHEDRAL_CW
            if hands[j] != odd
            else Chem.ChiralType.CHI_TETRAHEDRAL_CCW
        )
    graph = mol.GetMol()
    Chem.SanitizeMol(graph)
    nodes = [path[t] for t in range(1, n) if hands[(focus + t) % n] is not None]
    return "".join(letters(graph, nodes))


def exhaust(sites):
    _, sides = _sites(sites)
    active = [i for i, p in enumerate(sides) if p and p[0] != p[1]]
    arms = [compile_arm(sites, i) for i in active]
    inventory = [defaultdict(set) for _ in arms]
    checks = 0
    for h in product(
        *[(False, True) if i in active else (None,) for i in range(len(sites))]
    ):
        d = assignments(sites, h)
        for arm, seen in zip(arms, inventory, strict=True):
            result = arm.encode(h)
            assert result[1] == d[arm.focus].descriptor
            seen[result].add(word(h))
            checks += 1
    observed = set()
    for arm, seen in zip(arms, inventory, strict=True):
        for trace in map("".join, product("RS", repeat=len(active) - 1)):
            for descriptor in ("R", "S", "r", "s", None):
                got = arm.decode(trace, descriptor)
                assert set(got) == seen.get((trace, descriptor), set())
                if got:
                    assert len(got) == (2 if descriptor is None else 1)
                    if len(got) == 2:
                        assert stereo_key(sites, got[0]) == stereo_key(sites, got[1])
                    observed.add(descriptor)
    return checks, observed


def molecular():
    rnd = Random(6309)
    checks = 0
    for smiles in (
        "C[C@H]1[C@H](F)[C@@H](C)C1",
        "O1[C@H](F)[C@H](O)[C@H](F)1",
        "S1[C@H](F)[C@H](O)[C@H](F)1",
        "C([C@@H]1[C@H]([C@@H]([C@H]([C@H](O1)O)O)O)O)O",
    ):
        original = Chem.MolFromSmiles(smiles, sanitize=False)
        Chem.SanitizeMol(original)
        original_key = None
        order = list(range(original.GetNumAtoms()))
        for _ in range(3):
            mol = Chem.RenumberAtoms(original, order)
            ring, sites, h = read_ring_frame(mol)
            key = stereo_key(sites, h)
            if original_key is None:
                original_key = key
            assert key == original_key
            labels = letters(mol, ring)
            for focus, bit in enumerate(h):
                if bit is None:
                    continue
                trace, desc = encode(sites, h, focus)
                assert trace == molecular_arm(sites, h, focus)
                assert desc == labels[focus]
                assert all(
                    stereo_key(sites, x) == key
                    for x in decode(sites, focus, trace, desc)
                )
                checks += 1
            rnd.shuffle(order)
    return checks


def controls():
    p = [((9, 9, 9), 1), (1, 17), ((1, 1, 1), 1), 8, (1, 1), 16]
    h = [True, False, False, None, None, None]
    a = compile_arm(p, 1)
    cert = a.encode(h)
    p[0] = p[0][::-1]
    h[0] = not h[0]
    assert encode(p, h, 1) == cert
    assert word(h) in decode(p, 1, *cert)
    for z, k in [(p, 3), (p, -1), (p, True), ([8, 16, (1, 1)], 2)]:
        try:
            compile_arm(z, k)
        except ValueError:
            continue
        raise AssertionError("Invalid focus accepted")
    for readings in [("", "R"), ("??", "S"), ("RS", "?")]:
        try:
            a.decode(*readings)
        except ValueError:
            continue
        raise AssertionError("Invalid readings accepted")


def panel():
    path = ROOT / "docs/papers/data/ring-inverse-revision/data/configurations.tsv"
    a = compile_arm([(17, 1)] * 48, 0)
    seen = set()
    with path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            h = row["hand_at_locants_1_to_48"]
            trace, d = a.encode(h)
            assert d == (W + C)[0] and a.decode(trace, d) == (h,)
            assert trace not in seen
            seen.add(trace)
    assert len(seen) == 1287


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    cases = 0
    descriptors = set()
    for sites in (
        [(17, 1)] * 8,
        [(1, 17), (17, 1)] * 3,
        [8, (17, 1), (1, 9), (1, 17)],
        [(17, 1), 8, 8],
        [(1, 1), 16, (1, 9), (1, 1), 16, (9, 1)],
    ):
        n, labels = exhaust(sites)
        cases += n
        descriptors.update(labels)
    assert descriptors == {None, "S", "R", "s", "r"}
    controls()
    m = molecular()
    panel()
    print(
        f"{cases} hand/focus cases, {m} independently unrolled RDKit arm readings, "
        "and 1,287 distinct C48 arm codes passed."
    )


if __name__ == "__main__":
    main()
