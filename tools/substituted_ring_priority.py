"""Tetrahedral descriptors on a saturated carbon ring with two simple ligands per site."""

from itertools import combinations

from halocycloalkane_priority import Assignment

ALPHABET = frozenset((1, 6, 7, 8, 9, 16, 17, 35, 53))


def assignments(pairs, clockwise):
    """Frame is (previous carbon, next carbon, larger-Z side, smaller-Z side).

    Give a bool for distinct sides and None for identical sides. Each side is
    specified by its directly attached atom's atomic number, using 6 for Me.
    """
    word = tuple(tuple(sorted(pair, reverse=True)) for pair in pairs)
    h = tuple(clockwise)
    n = len(word)
    if n < 3 or len(h) != n or any(
        len(p) != 2 or any(type(z) is not int or z not in ALPHABET for z in p)
        for p in word
    ):
        raise ValueError("Expected a cycle and two admitted side groups per carbon")
    if any((x is not None if a == b else type(x) is not bool)
           for (a, b), x in zip(word, h)):
        raise ValueError("Specify parity exactly at sites with distinct side groups")

    def mismatch(j):
        for d in range(1, (n - 1) // 2 + 1):
            plus, minus = word[(j + d) % n], word[(j - d) % n]
            if plus != minus:
                return d, plus > minus
        return None

    physical = [mismatch(j) for j in range(n)]

    def letter(j, positive, duplicate=0):
        # Order real C > Me > duplicate C within atomic number six.
        # The direction flag breaks the tie when both carbons are real.
        keys = [(6, -1 if duplicate == -1 else 1, not positive),
                (6, -1 if duplicate == 1 else 1, positive),
                (word[j][0], 0, False), (word[j][1], 0, False)]
        odd = sum(a < b for a, b in combinations(keys, 2)) % 2
        return "R" if h[j] != odd else "S"

    def auxiliary(i, q, d):
        j = (i + q * d) % n
        m = physical[j]
        positive = m[1] if m and m[0] < n - d else q == -1
        return letter(j, positive, q if d == n - 1 else 0)

    out = []
    for i, m in enumerate(physical):
        if h[i] is None:
            out.append(Assignment(None, "identical sides", None, None))
        elif m is not None:
            d, pos = m
            out.append(Assignment(letter(i, pos), "1a", d, pos))
        else:
            ref = None
            for d in range(1, n):
                if h[(i + d) % n] is None:
                    continue
                a, b = auxiliary(i, 1, d), auxiliary(i, -1, d)
                if ref is None:
                    ref = a, b, d
                elif (a == ref[0]) != (b == ref[1]):
                    pos = a == ref[0]
                    out.append(Assignment(letter(i, pos), "4b", d, pos))
                    break
            else:
                if ref and ref[0] != ref[1]:
                    pos = ref[0] == "R"
                    out.append(Assignment(letter(i, pos).lower(), "5", ref[2], pos))
                else:
                    out.append(Assignment(None, "tie", None, None))
    return out
