"""Verify a cyclic window histogram directly and by its residue-phase decomposition."""
from collections import Counter
from itertools import combinations, product


def windows(word, width):
    """Count every starting site in each direction, counting palindromes twice."""
    n = len(word)
    return Counter(
        "".join(word[(start + sign * i) % n] for i in range(width))
        for sign in (-1, 1) for start in range(n)
    )


def padded(word, k, buffer):
    return "".join(symbol + buffer * (k-1) for symbol in word)


def reconstruct(original, width, k, buffer):
    result = Counter()
    for p in range(k):
        slots = range(p, width, k)
        for key, count in original[len(slots)].items():
            embedded = [buffer] * width
            for index, symbol in zip(slots, key, strict=True):
                embedded[index] = symbol
            result["".join(embedded)] += count
    return result


def ranks(histograms):
    classes = {}
    result = []
    for histogram in histograms:
        key = frozenset(histogram.items())
        if key not in classes:
            classes[key] = len(classes)
        result.append(classes[key])
    return result


def first_difference(rows, a, b):
    return next((w for w, row in enumerate(rows) if row[a] != row[b]), None)


def check(n, alphabet, factors):
    words = list(map("".join, product(alphabet, repeat=n)))
    profiles = [[windows(word, w) for w in range(n+2)] for word in words]
    base = [ranks(p[w] for p in profiles) for w in range(n+1)]
    pairs = {(a, b): first_difference(base, a, b) for a, b in combinations(range(len(words)), 2)}
    tests = 0
    for k, buffer in product(factors, alphabet + "#"):
        padded_words = [padded(word, k, buffer) for word in words]
        scaled = []
        # Include one additional circuit-crossing character in the phase test.
        for w in range(n*k+2):
            actual = [windows(word, w) for word in padded_words]
            for observed, profile in zip(actual, profiles, strict=True):
                assert observed == reconstruct(profile, w, k, buffer)
            scaled.append(ranks(actual))
        for (a, b), d in pairs.items():
            assert first_difference(scaled, a, b) == (None if d is None else k*(d-1)+1)
            tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable validation assertions.")
    total = sum(check(n, "01", (1, 2, 3)) for n in range(1, 7))
    total += check(4, "012", (2, 4))
    print(f"{total} first-distinction comparisons passed, including dihedrally equivalent pairs.")
    print("All signed raw histograms equal their phase reconstruction, including wraparound.")
