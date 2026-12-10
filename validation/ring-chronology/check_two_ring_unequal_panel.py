"""Recover four indexed donor words from sparse measurements of unequal donor-bearing rings."""

import sys
from collections import Counter, defaultdict
from pathlib import Path
from random import Random

from check_mixed_ring_reconstruction import physical_mask
from check_mixed_rule_ring_switch import CCW, CW, DOUBLE, word_ring
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import read


def key(bits):
    hands = [bool(bit) == bool(i % 2) for i, bit in enumerate(bits)]
    value = 0
    for hand in hands[1:]:
        value = 2 * value + (hand == hands[0])
    return 2 * value + hands[0]


def half(words, force):
    geometry = ((force,), (False,))
    ring, root = word_ring(1, words, geometry, False)
    mol = Chem.RWMol(ring)
    assert root == 0
    mol.GetAtomWithIdx(root).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    caps = [
        a.GetIdx()
        for a in mol.GetAtomWithIdx(root).GetNeighbors()
        if a.GetAtomicNum() in (9, 17)
    ]
    assert len(caps) == 2
    for i in sorted(caps, reverse=True):
        mol.RemoveAtom(i)
    heads = [a.GetIdx() for a in mol.GetAtomWithIdx(root).GetNeighbors()]
    donors = [a.GetIdx() for a in mol.GetAtoms() if a.GetChiralTag() in (CW, CCW)]
    t = len(words[0])
    assert len(donors) == 2 * t
    return mol.GetMol(), heads[0], (donors[:t], donors[t:])


def build(words, force=False):
    left, ref, arms = half(words[:2], force)
    right, other, others = half(words[2:], False)
    offset = left.GetNumAtoms()
    mol = Chem.RWMol(Chem.CombineMols(left, right))
    mol.AddBond(0, offset, DOUBLE)
    axis = mol.GetBondBetweenAtoms(0, offset)
    axis.SetStereoAtoms(ref, offset + other)
    axis.SetStereo(Chem.BondStereo.STEREOCIS)
    Chem.SanitizeMol(mol)
    arm_ids = (*arms, *([offset + i for i in arm] for arm in others))
    return mol.GetMol(), axis.GetIdx(), arm_ids


def measure(built, row, col, partner):
    initial, axis, donors = built
    mol = Chem.Mol(initial)
    for arm_ids, mask in zip(donors, (0, row, 0, col), strict=True):
        flips = physical_mask(len(arm_ids), mask >> 1, mask & 1)
        for j, (atom, flip) in enumerate(zip(arm_ids, flips, strict=True)):
            if bool(flip) ^ (partner and j == 0):
                mol.GetAtomWithIdx(atom).InvertChirality()
    result = read(mol, bond_index=axis)
    code = {"seqTrans": "e", "seqCis": "z"}.get(result.descriptor, result.descriptor)
    for obj in (*mol.GetAtoms(), *mol.GetBonds()):
        obj.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    db = mol.GetBondWithIdx(axis)
    actual = db.GetProp("_CIPCode") if db.HasProp("_CIPCode") else None
    assert actual == code, (row, col, partner, code, actual)
    return actual


def reconstruct(table, t, u):
    rows, cols = defaultdict(list), defaultdict(list)
    for (m, b), label in table.items():
        rows[m].append(label)
        cols[b].append(label)
    (delta,) = [m for m in range(1 << t) if all(x is None for x in rows[m])]
    (gamma,) = [b for b in range(1 << u) if all(x is None for x in cols[b])]
    neighbors = defaultdict(list)
    for (m, b), label in table.items():
        if label is None:
            assert m == delta or b == gamma
            continue
        i, j = (m ^ delta).bit_length() - 1, (b ^ gamma).bit_length() - 1
        # Vertex t+j is the j-th bit of the shorter ring's left key.
        opposite = label.upper() == "E"
        neighbors[i].append((t + j, opposite))
        neighbors[t + j].append((i, opposite))
        assert label.islower() == ((i == 0) != (j == 0))
    bits = {0: 0}
    stack = [0]
    while stack:
        v = stack.pop()
        for w, xor in neighbors[v]:
            bit = bits[v] ^ xor
            if w not in bits:
                bits[w] = bit
                stack.append(w)
            assert bits[w] == bit
    assert len(bits) == t + u, (
        "The strict molecular readings must connect every donor bit"
    )
    x = sum(bits[i] << i for i in range(t))
    y = sum(bits[t + j] << j for j in range(u))
    solution = x, x ^ delta, y, y ^ gamma
    opposite = tuple(
        k ^ ((1 << width) - 1) for k, width in zip(solution, (t, t, u, u), strict=True)
    )
    return {solution, opposite}, gamma


def run(t, u, seed):
    rng = Random(seed)
    words = tuple(tuple(rng.randrange(2) for _ in range(n)) for n in (t, t, u, u))
    built = build(words)
    table = {}
    for m in range(1 << t):
        high = m >> (t - u)
        for b in (high, high ^ ((1 << u) - 1)):
            values = [measure(built, m, b, partner) for partner in (False, True)]
            assert values[0] == values[1]
            table[m, b] = values[0]
    recovered, gamma = reconstruct(table, t, u)
    original = tuple(key(bits) for bits in words)
    alternative = tuple(key((1 - bits[0], *bits[1:])) for bits in words)
    assert recovered == {original, alternative}
    # Force the first designated arm to win at the long end via Z against E.
    # The short end is strict at gamma XOR 1. Its sign distinguishes the two solutions.
    forced = build(words, force=True)
    column = gamma ^ 1
    readings = [measure(forced, 0, column, partner) for partner in (False, True)]
    for keys, code in zip((original, alternative), readings, strict=True):
        assert code == ("z" if keys[2] > (keys[3] ^ column) else "e")
    assert set(readings) == {"z", "e"}
    print(
        f"{t}/{u} donors: {len(table)} mask pairs, two assignments, connected XOR graph, calibration {readings}.",
        dict(Counter(table.values())),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for t, u, seed in ((4, 2, 419), (6, 4, 1385)):
        run(t, u, seed)
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "and public reader agreed on 324 molecular readings.",
    )
