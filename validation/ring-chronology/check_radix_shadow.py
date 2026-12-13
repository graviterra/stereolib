"""Replay the centered two-dimensional radix and its exact sign equations."""

import json
from itertools import combinations, product
from random import Random

R = 12
MIN_M = 1 << 15
AXES = ((1, 0), (0, 1), (-1, 0), (0, -1))
TYPES = ((1, 0), (0, 1), (1, 1))
DIGITS = (TYPES[0], TYPES[2])


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def total(vectors):
    x = y = 0
    for i, j in vectors:
        x += i
        y += j
    return x, y


def parity(v):
    return v[0] % 2, v[1] % 2


def norm2(v):
    x, y = v
    return x * x + x * y + 2 * y * y


def power(v, j):
    x, y = v
    for _ in range(j):
        x, y = -2 * y, x + y
    return x, y


def divide(z, digit):
    # B Z² is exactly the vectors with even first coordinate.
    bit = z[0] % 2
    x, y = sub(z, digit) if bit else z
    assert x % 2 == 0 and (z[0] - (1 - bit) * digit[0]) % 2 == 1
    quotient = (y + x // 2, -x // 2)
    assert power(quotient, 1) == (x, y)
    return bit, quotient


def copies(j):
    for i, b in enumerate(AXES):
        for t in range(R):
            yield j + 6 * (R * i + t), b


def layout(m):
    assert m >= MIN_M and m % 4 == 0
    j = 2 * (m.bit_length() - 4)
    q = 1 << (j // 2)
    assert 8 * q <= m < 16 * q
    assert 33 * m + 32 * (48 * R + 5 * q) < 32 * 22 * q
    assert 8 * 11**2 < 7 * R**2
    assert 2 * (16 * q + 10) < 5 * m
    pairs = [(power(DIGITS[0], i), power(DIGITS[1], i)) for i in range(j)]
    assert all(
        norm2(v) == norm2(a) << i
        for i, pair in enumerate(pairs)
        for v, a in zip(pair, DIGITS, strict=True)
    )
    assert total(power(b, j) for _, b in copies(j)) == (0, 0)
    for index, b in copies(j):
        assert index == len(pairs)
        shift = power(b, j)
        assert norm2(shift) == q**2 * norm2(b)
        for offset in ((0, 0), shift):
            for a, c in combinations(TYPES, 2):
                pairs.append((add(a, offset), add(c, offset)))
    assert parity(total(a for a, _ in pairs)) == (1, 1)
    pairs[j] = pairs[j][::-1]
    assert parity(total(a for a, _ in pairs)) == (0, 0)
    assert {parity(sub(a, b)) for a, b in pairs} == set(TYPES)
    for a, b in pairs:
        # Flipping one arm changes the signed vector by ±(a+b) or ±(a-b).
        assert max(map(abs, (*add(a, b), *sub(a, b)))) < m // 2
    return j, pairs


def baseline(selected, j):
    choices = {b: [] for b in AXES}
    for i, b in copies(j):
        shift = power(b, j)
        match = next(
            (lo, hi)
            for lo in range(i, i + 3)
            for hi in range(i + 3, i + 6)
            if sub(selected[hi], selected[lo]) == shift
        )
        choices[b].append(match)
    return choices


def solve(pairs, j, word, target):
    selected = [p[w] for p, w in zip(pairs, word, strict=True)]
    syndrome = total(sub(b, a) for (a, b), w in zip(pairs, word, strict=True) if w)
    assert parity(syndrome) == parity(total(selected))
    if parity(target) != parity(syndrome):
        raise ValueError("target violates a binary check")
    y = tuple(x // 2 for x in add(target, total(selected)))
    choices = baseline(selected, j)
    subset = {lo for group in choices.values() for lo, _ in group}
    f = total(selected[i] for i in subset)
    assert norm2(sub(total(selected[j:]), add(f, f))) <= (48 * R) ** 2
    z = sub(y, f)
    for i in range(j):
        bit, z = divide(z, DIGITS[word[i]])
        if bit:
            subset.add(i)
    assert sub(y, total(selected[i] for i in subset)) == power(z, j)
    assert norm2(z) < 11**2 and max(map(abs, z)) < R
    for b, group in choices.items():
        swaps = max(0, b[0] * z[0] + b[1] * z[1])
        for lo, hi in group[:swaps]:
            subset.remove(lo)
            subset.add(hi)
    assert total(selected[i] for i in subset) == y
    # Evaluate both homogeneous arm rows directly, without dividing by two.
    left = right = 0
    for i, ((a, b), w) in enumerate(zip(pairs, word, strict=True)):
        s = 1 if i in subset else -1
        t = -s if w else s
        left += (a[0] + b[0]) * s + (a[0] - b[0]) * t
        right += (a[1] + b[1]) * s + (a[1] - b[1]) * t
    assert (left, right) == add(target, target)
    return z


def local_checks():
    # All six-site selections, including the exceptional order reversal.
    j, pairs = layout(MIN_M)
    for bits in product(range(2), repeat=6):
        selected = [(0, 0)] * j + [p[bits[i % 6]] for i, p in enumerate(pairs[j:])]
        assert all(len(group) == R for group in baseline(selected, j).values())
    # For each six-digit reading, its 64 subsets exhaust the 64 cosets
    # modulo B^6 Z². Recover each digit exactly by division.
    for word in product(range(2), repeat=6):
        vectors = [power(DIGITS[w], i) for i, w in enumerate(word)]
        for bits in product(range(2), repeat=6):
            z = total(v for v, b in zip(vectors, bits, strict=True) if b)
            for w, expected in zip(word, bits, strict=True):
                bit, z = divide(z, DIGITS[w])
                assert bit == expected
            assert z == (0, 0)


def run():
    local_checks()
    rng = Random(713)
    sizes = [MIN_M, 2**16 - 4, 2**16, 2**20 - 4, 2**20, 2**20 + 4, 2**64, 2**127 - 4]
    tested = largest = 0
    directions = set()
    for m in sizes:
        j, pairs = layout(m)
        h = len(pairs)
        for case in range(80):
            # The first group has a nonnegative shift from ordinary arms.
            ordinary = 2 * (m // 128)
            shift = ordinary if case < 32 else rng.randrange(ordinary + 1)
            if case < 32:
                target = (
                    shift + (-m // 2, 0, m // 2, 1)[case % 4],
                    (-m // 2, 0, m // 2, -1)[case // 4 % 4],
                )
                word = [case // 16] * h
            else:
                target = (
                    shift + rng.randint(-m // 2, m // 2),
                    rng.randint(-m // 2, m // 2),
                )
                word = [rng.randrange(2) for _ in range(h)]
            # Reconstruct the centered left sides from the counts of each
            # sign, even at group sizes too large to enumerate the controls.
            for value, arms, neg in zip(target, (ordinary, 0), (shift, 0), strict=True):
                negatives = value - neg + m // 2
                assert 0 <= negatives <= m
                signed_sum = m - 2 * negatives + arms - 2 * neg
                assert arms - signed_sum == 2 * value
                assert (negatives + neg - value) % 2 == 0
            # Correct both parities using the two unshifted pairs with
            # respective differences e_1 and e_2 modulo two.
            current = total(p[w] for p, w in zip(pairs, word, strict=True))
            dx, dy = parity(sub(target, current))
            word[j + 2] ^= dx
            word[j + 1] ^= dy
            z = solve(pairs, j, word, target)
            largest = max(largest, *map(abs, z))
            directions.update(b for b in AXES if b[0] * z[0] + b[1] * z[1] > 0)
            tested += 1
        for b in TYPES:
            try:
                solve(pairs, j, word, add(target, b))
            except ValueError as exc:
                assert str(exc) == "target violates a binary check"
            else:
                raise AssertionError("wrong parity accepted")
    assert directions == set(AXES)
    return {
        "group_sizes": sizes,
        "correction_copies_per_direction": R,
        "six_site_selections": 64,
        "six_digit_subsets": 64**2,
        "signed_targets": tested,
        "wrong_parities_rejected": 3 * len(sizes),
        "swap_directions_used": len(directions),
        "maximum_residual_coordinate": largest,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(run(), indent=2))
