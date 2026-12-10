"""Recover the two-end donor assignments from central bond readings under right-arm inversions."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from random import Random

from check_two_ring_alkene_hands import molecule, observed
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def donor_bits(tags, t):
    """Bits of the input clockwise tags, ordered outward along one arm."""
    return tuple((tags >> j) & 1 for j in range(t))


def key(tags, t):
    # The donor frame (inward, outward, halogen, H) changes priority parity at Br.
    letters = [x ^ int(j % 2 == 0) for j, x in enumerate(donor_bits(tags, t))]
    value = 0
    for letter in letters[1:]:
        value = 2 * value + int(letter == letters[0])
    return 2 * value + letters[0]


def inverted(arms, a, b):
    return (arms[0], arms[1] ^ a, arms[2], arms[3] ^ b)


def partner(arms):
    return tuple(tags ^ 1 for tags in arms)


def ring(arms, force=False):
    """The four arm specifications use tagged CH(F), CH(Br); cis references are first arms."""

    def end(left, right, geometry):
        return (donor_bits(left, 2) + donor_bits(right, 2), geometry)

    sides = (
        end(*arms[:2], (True, False) if force else (False, False)),
        end(*arms[2:], (False, False)),
    )
    return molecule(sides, spacers=1, cis=True)


def model(arms, t):
    left, right, other_left, other_right = (key(tags, t) for tags in arms)
    if left == right or other_left == other_right:
        return None
    # Supplied first carriers on the two ends are cis.
    result = "Z" if (left > right) == (other_left > other_right) else "E"
    odd_rule5 = ((left ^ right) == 1) != ((other_left ^ other_right) == 1)
    return result.lower() if odd_rule5 else result


def decode(profile, t):
    """Read the absent row/column and just 2t-1 strict cells along a bipartite tree."""
    count = 1 << t
    (missing_a,) = [
        a for a in range(count) if all(profile[a, b] is None for b in range(count))
    ]
    (missing_b,) = [
        b for b in range(count) if all(profile[a, b] is None for a in range(count))
    ]
    tags_by_key = {key(tags, t): tags for tags in range(count)}
    # A tag inversion changes a key by the same XOR difference for every starting tag.
    masks = {key(0, t) ^ key(flip, t): flip for flip in range(count)}
    samples = 0

    def mismatch(j, k):
        nonlocal samples
        samples += 1
        reading = profile[missing_a ^ masks[1 << j], missing_b ^ masks[1 << k]]
        return int(reading.upper() == "E")

    # Set the low bit of the second endpoint's left key to zero as a trial.
    x = sum(mismatch(j, 0) << j for j in range(t))
    u = sum((mismatch(0, k) ^ (x & 1)) << k for k in range(1, t))
    assert samples == 2 * t - 1
    first, third = tags_by_key[x], tags_by_key[u]
    trial = (first, first ^ missing_a, third, third ^ missing_b)
    return {trial, partner(trial)}


def observations(arms, t, read):
    return {
        (a, b): read(inverted(arms, a, b)) for a, b in product(range(1 << t), repeat=2)
    }


def as_smiles(mol):
    mol = Chem.Mol(mol)
    Chem.SetDoubleBondNeighborDirections(mol)
    smiles = Chem.MolToSmiles(mol, isomericSmiles=True)
    parsed = Chem.MolFromSmiles(smiles)
    assert parsed is not None and Chem.MolToSmiles(parsed) == smiles
    return smiles


def check_molecules():
    # Each translated mask panel uses these same 256 specified physical structures.
    inputs = list(product(range(4), repeat=4))
    labels = {arms: observed(ring(arms), 0) for arms in inputs}
    assert all(label == model(arms, 2) for arms, label in labels.items())
    profiles, pooled = defaultdict(set), defaultdict(set)
    for arms in inputs:
        table = observations(arms, 2, labels.__getitem__)
        assert decode(table, 2) == {arms, partner(arms)}
        # The sparse schedule is indexed by changes in the arm key, so translate
        # to physical right-arm hand inversions before reading RDKit's result.
        physical = {key(0, 2) ^ key(tags, 2): tags for tags in range(4)}
        sparse = {(a, b): table[physical[a], physical[b]] for a, b in fixed_panel(2, 2)}
        recovered = sparse_decode(sparse, 2, 2)
        assert recovered == {
            tuple(key(tags, 2) for tags in s) for s in (arms, partner(arms))
        }
        signed = tuple(table.values())
        profiles[signed].add(arms)
        pooled[tuple(label.upper() if label else None for label in signed)].add(arms)
    exact = {frozenset((a, partner(a))) for a in inputs}
    assert len(exact) == 128
    assert {frozenset(group) for group in profiles.values()} == exact
    assert {frozenset(group) for group in pooled.values()} == exact
    check_optimal_molecular_designs(labels, exact)
    # Force the first-end winner with Z/E. Choose a strict second-end mask from its table.
    for group in exact:
        a, b = sorted(group)
        table = observations(a, 2, labels.__getitem__)
        right_mask = next(j for j in range(4) if any(table[i, j] for i in range(4)))
        readings = [
            observed(ring(inverted(s, 0, right_mask), force=True), 0) for s in (a, b)
        ]
        assert {letter.upper() for letter in readings} == {"E", "Z"}

    # Auxiliary letter pairs RR, SS | RR, SR and their simultaneous first-donor inversions.
    def letters(tags):
        bits = donor_bits(tags, 2)
        return "".join("R" if x else "S" for x in (1 ^ bits[0], bits[1]))

    first = (2, 1, 2, 3)
    second = partner(first)
    for arms, expected in [
        (first, ("RR", "SS", "RR", "SR")),
        (second, ("SR", "RS", "SR", "RR")),
    ]:
        assert tuple(map(letters, arms)) == expected
        assert "".join(expected).count("R") == 5
        assert donor_letters_match(ring(arms), expected)
    assert observations(first, 2, labels.__getitem__) == observations(
        second, 2, labels.__getitem__
    )
    smiles = [as_smiles(ring(arms)) for arms in (first, second)]
    assert smiles[0] != smiles[1]
    mirror = tuple(arm ^ 3 for arm in first)
    assert as_smiles(ring(mirror)) != smiles[1]
    print("Diastereomer witnesses:", *smiles, sep="\n")
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "256 assignments, 4096 mask readings, 128 twofold classes,"
        " 256 forced-end readings. Central readings:",
        dict(Counter(labels.values())),
    )


def donor_letters_match(mol, expected):
    """Check physical donor letters against the molecular assignment in atom order."""
    rdCIPLabeler.AssignCIPLabels(mol)
    tags = [
        a.GetProp("_CIPCode")
        for a in mol.GetAtoms()
        if a.GetChiralTag()
        in (Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
    ]
    return "".join(tags) == "".join(expected)


def check_longer_model():
    rng = Random(632941)
    for _ in range(64):
        arms = tuple(rng.randrange(16) for _ in range(4))
        table = observations(arms, 4, lambda a: model(a, 4))
        assert decode(table, 4) == {arms, partner(arms)}
        assert observations(partner(arms), 4, lambda a: model(a, 4)) == table
    print(
        "Four-donor model: 64 sampled assignments, 256 masks each; all recovered up to the first-donor inversions."
    )


def fixed_panel(t, u):
    """Connect each longer mask to its high-bit prefix and the complementary prefix."""
    if t < u:
        return [(b, a) for a, b in fixed_panel(u, t)]
    panel = []
    for a in range(1 << t):
        prefix = a >> (t - u)
        panel.extend(((a, prefix), (a, prefix ^ ((1 << u) - 1))))
    return panel


def sparse_decode(table, t, u):
    """Recover the tie masks and solve the XOR constraints using only scheduled cells."""
    strict_rows = {a for (a, b), code in table.items() if code}
    strict_cols = {b for (a, b), code in table.items() if code}
    (delta_a,) = set(range(1 << t)) - strict_rows
    (delta_b,) = set(range(1 << u)) - strict_cols
    edges = [[] for _ in range(t + u)]
    for (a, b), code in table.items():
        if code is None:
            assert a == delta_a or b == delta_b
            continue
        j = (a ^ delta_a).bit_length() - 1
        k = t + (b ^ delta_b).bit_length() - 1
        parity = int(code.upper() == "E")
        edges[j].append((k, parity))
        edges[k].append((j, parity))
    bits = {0: 0}
    queue = [0]
    for vertex in queue:
        for neighbor, parity in edges[vertex]:
            value = bits[vertex] ^ parity
            if neighbor in bits:
                assert bits[neighbor] == value
            else:
                bits[neighbor] = value
                queue.append(neighbor)
    assert len(bits) == t + u
    x = sum(bits[j] << j for j in range(t))
    z = sum(bits[t + k] << k for k in range(u))
    return {
        (x ^ a, x ^ a ^ delta_a, z ^ b, z ^ b ^ delta_b)
        for a, b in ((0, 0), ((1 << t) - 1, (1 << u) - 1))
    }


def key_reading(x, z, delta_a, delta_b, a, b):
    first, second = a ^ delta_a, b ^ delta_b
    if not first or not second:
        return None
    letter = "Z" if (x > (x ^ first)) == (z > (z ^ second)) else "E"
    return letter.lower() if (first == 1) != (second == 1) else letter


def check_sparse_model():
    runs = 0
    rng = Random(91371)
    for t, u in ((2, 2), (2, 4), (4, 4), (6, 2), (4, 6)):
        panel = fixed_panel(t, u)
        assert len(set(panel)) == len(panel) == 2 << max(t, u)
        for da, db in product(range(1 << t), range(1 << u)):
            x, z = rng.randrange(1 << t), rng.randrange(1 << u)
            table = {(a, b): key_reading(x, z, da, db, a, b) for a, b in panel}
            assert (x, x ^ da, z, z ^ db) in sparse_decode(table, t, u)
            runs += 1
        # If row a has only one measurement, in column b, select delta_b=b.
        # Only row a could distinguish a flip of the low bit at the first end.
        for a, b in panel:
            da, db = a ^ 1, b
            for i, j in panel:
                if i != a or j == b:
                    assert key_reading(0, 0, da, db, i, j) == key_reading(
                        1, 0, da, db, i, j
                    )
    print("Sparse fixed panels recovered every offset pair at five width pairs:", runs)


def check_adaptive_depth(partitions, classes, depth):
    @cache
    def possible(remaining, steps):
        if remaining.bit_count() <= 1:
            return True
        if steps == 0:
            return False
        for partition in partitions:
            children = sorted(
                (remaining & group for group in partition),
                key=int.bit_count,
                reverse=True,
            )
            if children[0] != remaining and all(
                possible(c, steps - 1) for c in children
            ):
                return True
        return False

    initial = (1 << classes) - 1
    assert not possible(initial, depth - 1) and possible(initial, depth)
    possible.cache_clear()


def check_optimal_molecular_designs(labels, groups):
    """Search subsets and decision trees using only the molecular response table."""
    reps = sorted(min(pair) for pair in groups)
    masks = list(product(range(4), repeat=2))
    for retain_case, depth in ((True, 5), (False, 6)):
        partitions = []
        for a, b in masks:
            by_result = defaultdict(int)
            for i, arms in enumerate(reps):
                code = labels[inverted(arms, a, b)]
                answer = code if retain_case or code is None else code.upper()
                by_result[answer] |= 1 << i
            partitions.append(tuple(by_result.values()))

        # Distinguishing a pair requires including at least one query in its
        # separator. Supersets of another separator impose no extra condition.
        separators = set()
        for i, j in combinations(range(len(reps)), 2):
            pair = (1 << i) | (1 << j)
            separators.add(
                sum(
                    1 << k
                    for k, partition in enumerate(partitions)
                    if all(group & pair != pair for group in partition)
                )
            )
        constraints = []
        for subset in sorted(separators, key=int.bit_count):
            if all(subset & prev != prev for prev in constraints):
                constraints.append(subset)
        for size in range(1, 9):
            designs = 0
            for chosen in combinations(range(16), size):
                selected = sum(1 << k for k in chosen)
                designs += all(selected & required for required in constraints)
            if designs:
                break
        assert (size, designs) == (8, 56)

        check_adaptive_depth(partitions, len(reps), depth)
        print(
            "Two-donor molecular designs, retain case:",
            retain_case,
            "fixed minimum:",
            size,
            "optimal fixed panels:",
            designs,
            "adaptive minimum:",
            depth,
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_molecules()
    check_longer_model()
    check_sparse_model()
