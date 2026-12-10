"""Recover both indexed donor-hand sequences from the root labels of right-arm probes."""

from collections import Counter
from functools import cache
from itertools import product
from random import Random

from check_mixed_rule_ring_switch import word_ring
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def bit_word(value, width):
    return tuple((value >> shift) & 1 for shift in reversed(range(width)))


def frame_bits(t, like_word, first_r):
    """Convert the arm key to its physical (inward,outward,X,H) CW bits."""
    hands = (
        first_r,
        *(first_r if like else 1 - first_r for like in bit_word(like_word, t - 1)),
    )
    return tuple(hand if i % 2 else 1 - hand for i, hand in enumerate(hands))


def physical_mask(t, q, e):
    # Flipping the first auxiliary hand flips every equality to that hand.
    return (e, *(e ^ bit for bit in bit_word(q, t - 1)))


def root_code(a, left_r, b, right_r, cw):
    if a == b and left_r == right_r:
        return None
    left_wins = (a, left_r) > (b, right_r)
    code = "R" if bool(cw) != left_wins else "S"
    return code.lower() if a == b else code


def decode(t, cw, query, adaptive):
    # The decoder observes only indexed root labels and the known focus frame.
    width = t - 1
    rows = {q: query(q, 0) for q in range(1 << width)}
    second = {} if adaptive else {q: query(q, 1) for q in rows}
    (match,) = [q for q, code in rows.items() if code not in ("R", "S")]

    def left_wins(code):
        return (code.upper() == "R") != bool(cw)

    a = sum(1 << i for i in range(width) if left_wins(rows[match ^ (1 << i)]))
    b = a ^ match
    if rows[match] is None:
        if adaptive:
            second[match] = query(match, 1)
        left_r = right_r = int(left_wins(second[match]))
    else:
        left_r = int(left_wins(rows[match]))
        right_r = 1 - left_r
    return (a, left_r, b, right_r), len(rows) + len(second)


def molecular_table(t, cw, renumber):
    """Assign each physical hand combination once, before decoding any probe."""
    words = tuple(product((0, 1), repeat=t))
    out = {}
    rng = Random(40267)
    for left, right in product(words, repeat=2):
        mol, root = word_ring(1, (left, right), ((True,), (True,)), cw)
        if renumber:
            order = list(range(mol.GetNumAtoms()))
            rng.shuffle(order)
            mol, root = Chem.RenumberAtoms(mol, order), order.index(root)
        for a in mol.GetAtoms():
            if a.HasProp("_CIPCode"):
                a.ClearProp("_CIPCode")
        rdCIPLabeler.AssignCIPLabels(mol)
        focus = mol.GetAtomWithIdx(root)
        out[left, right] = (
            focus.GetProp("_CIPCode") if focus.HasProp("_CIPCode") else None
        )
    return out


def decode_winners(t, query, adaptive):
    """Read +1 for a left win, -1 for a right win, or zero for a tie."""
    size = 1 << t
    # The last two masks differ above the least significant bit.
    order = [m for m in range(size) if m not in (0, 2)] + [0, 2]
    seen = {}
    if adaptive:
        for i, m in enumerate(order[:-1]):
            seen[m] = query(m)
            if seen[m] == 0:
                delta = m
                remaining = order[i + 1 :]
                # Only the group differing at the last bit has size one.
                omit = next(k for k in remaining if k != delta ^ 1)
                seen.update((k, query(k)) for k in remaining if k != omit)
                break
        else:
            delta = order[-1]
    else:
        seen = {m: query(m) for m in order}
        (delta,) = [m for m, result in seen.items() if result == 0]
    # In each group the comparison depends only on the left bit at the
    # most significant difference from delta. Recover every indexed bit.
    bits = {}
    for m, outcome in seen.items():
        if m != delta:
            j = (m ^ delta).bit_length() - 1
            bit = int(outcome == 1)
            assert bits.setdefault(j, bit) == bit
    assert len(bits) == t
    x = sum(bit << j for j, bit in bits.items())
    y = x ^ delta
    return (x >> 1, x & 1, y >> 1, y & 1), len(seen)


def make_probe(t, cw, original, molecules):
    a, l, b, r = original
    left, right = frame_bits(t, a, l), frame_bits(t, b, r)

    def query(q, e):
        if molecules is None:
            return root_code(a, l, b ^ q, r ^ e, cw)
        flipped = tuple(
            x ^ y for x, y in zip(right, physical_mask(t, q, e), strict=True)
        )
        return molecules[left, flipped]

    return query


def exhaustive(t, cw, molecules=None):
    n = 1 << (t - 1)
    costs = Counter()
    winner_costs = Counter()
    for a, l, b, r in product(range(n), range(2), range(n), range(2)):
        original = a, l, b, r
        query = make_probe(t, cw, original, molecules)
        for adaptive in (False, True):
            recovered, queries = decode(t, cw, query, adaptive)
            assert recovered == original, (t, cw, adaptive, original, recovered)
            assert queries == (n + (l == r) if adaptive else 2 * n)
            if adaptive:
                costs[queries] += 1

        def winner(mask, probe=query):
            label = probe(mask >> 1, mask & 1)
            if label is None:
                return 0
            return 1 if (label.upper() == "R") != bool(cw) else -1

        for adaptive in (False, True):
            recovered, queries = decode_winners(t, winner, adaptive)
            assert recovered == original, (t, cw, adaptive, original, recovered)
            winner_costs[adaptive, queries] += 1
    assert costs == {n: 2 * n * n, n + 1: 2 * n * n}
    assert winner_costs == {(True, 2 * n - 1): 4 * n * n, (False, 2 * n): 4 * n * n}


def hard_pair():
    # At t=4, A=3 and B=6 coincide after q=5. Both all-e=0 transcripts
    # are identical; only (5,1) distinguishes (l,r)=(0,0) from (1,1).
    labels = [
        [root_code(3, l, 6 ^ q, l ^ e, True) for q, e in product(range(8), range(2))]
        for l in range(2)
    ]
    probes = list(product(range(8), range(2)))
    assert [p for p, x, y in zip(probes, *labels, strict=True) if x != y] == [(5, 1)]
    # Moving the match and exchanging right first hands constructs such
    # a pair for each omitted probe of the nonadaptive experiment.
    for omitted in probes:
        q0, e0 = omitted
        differences = [
            p
            for p in probes
            if root_code(3, 0, 3 ^ q0 ^ p[0], 1 ^ e0 ^ p[1], True)
            != root_code(3, 1, 3 ^ q0 ^ p[0], e0 ^ p[1], True)
        ]
        assert differences == [omitted]


def winner_lower_bounds(t):
    size = 1 << t

    def sign(x, y, m):
        return (x > (y ^ m)) - (x < (y ^ m))

    for omitted in range(size):
        # Static: hold delta fixed. Only the omitted mask reads the last
        # bit; flipping it simultaneously on X and Y changes only that probe.
        delta = omitted ^ 1
        assert [
            m for m in range(size) if sign(0, delta, m) != sign(1, delta ^ 1, m)
        ] == [omitted]
        # Adaptive: if X=0, every answer is a right win until the tie.
        # Two unqueried masks leave two choices for Y on that same transcript.
        assert all(sign(0, omitted, m) == -1 for m in range(size) if m != omitted)


def optimal_depth_from_molecules(table, discard_case):
    """Search all right-arm inversion decision trees using only the label table."""
    states = list(table)
    masks = sorted({right for _, right in states})
    partitions = []
    for mask in masks:
        groups = {}
        for index, (left, right) in enumerate(states):
            inverted = tuple(bit ^ flip for bit, flip in zip(right, mask, strict=True))
            label = table[left, inverted]
            if label and discard_case:
                label = label.upper()
            groups[label] = groups.get(label, 0) | (1 << index)
        partitions.append(tuple(groups.values()))

    @cache
    def can_distinguish(candidates, remaining):
        if candidates.bit_count() <= 1:
            return True
        if remaining == 0:
            return False
        for partition in partitions:
            groups = sorted(
                (candidates & group for group in partition),
                key=int.bit_count,
                reverse=True,
            )
            if groups[0] == candidates:
                continue
            if all(can_distinguish(group, remaining - 1) for group in groups):
                return True
        return False

    all_states = (1 << len(states)) - 1
    lower, upper = 0, len(masks)
    assert can_distinguish(all_states, upper)
    while upper - lower > 1:
        depth = (lower + upper) // 2
        if can_distinguish(all_states, depth):
            upper = depth
        else:
            lower = depth
    can_distinguish.cache_clear()
    return upper


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for t in (2, 4, 6):
        winner_lower_bounds(t)
        for cw in (False, True):
            exhaustive(t, cw)
    hard_pair()
    fresh = 0
    for t, cw, renumber in product((2, 4), (False, True), (False, True)):
        table = molecular_table(t, cw, renumber)
        exhaustive(t, cw, table)
        if cw and not renumber:
            optimum = tuple(
                optimal_depth_from_molecules(table, blind) for blind in (False, True)
            )
            assert optimum == ((3, 3) if t == 2 else (9, 15)), optimum
            print(f"Optimal depths from the molecular table at t={t}: {optimum}")
        fresh += len(table)
    print(
        "RDKit", rdBase.rdkitVersion, "verified", fresh, "fresh molecular assignments."
    )
    print("Winner-only adaptive maxima: 3, 15, 63; nonadaptive: 4, 16, 64.")
    print(
        "Case-sensitive adaptive maxima for 2, 4, 6 donors per arm: 3, 9, 33; nonadaptive: 4, 16, 64."
    )


if __name__ == "__main__":
    main()
