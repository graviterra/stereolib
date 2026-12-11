"""Indexed descriptors for noncubic outward-H prisms with C and H isotopes."""

if __package__:
    from .prism_isotope_descriptors import _first_asymmetries
else:
    from prism_isotope_descriptors import _first_asymmetries


def _mass_ranks(word, light):
    # 0 is unspecified. Natural C lies between 12C and 13C and natural H
    # between 1H and 2H on the pinned Rule 2 scale.
    ranks = []
    for mass in word:
        if type(mass) is not int or mass < 0:
            raise ValueError("Expected nonnegative integer isotope mass numbers")
        ranks.append(2 * mass if mass else 2 * light + 1)
    return tuple(ranks)


def joint_prism_descriptors(lower_c, upper_c, lower_h, upper_h):
    """Read four aligned mass-number words in counterclockwise order from above.

    Return (lower, upper) descriptor strings. Each H is attached to the C
    at the same column on the same face. Zero denotes unspecified isotope.
    The length must be 3 or at least 5. Time and space are linear in length.
    """
    carbon = tuple(_mass_ranks(w, 12) for w in (lower_c, upper_c))
    hydrogen = tuple(_mass_ranks(w, 1) for w in (lower_h, upper_h))
    n = len(carbon[0])
    if n < 3 or n == 4 or any(len(w) != n for w in (*carbon, *hydrogen)):
        raise ValueError("Expected four equal-length noncubic prism words (n = 3 or n >= 5)")
    cr = tuple(_first_asymmetries(w) for w in carbon)
    hr = tuple(_first_asymmetries(w) for w in hydrogen)

    def letter(face, j):
        other = 1 - face
        # An exact reflection has radius zero in _first_asymmetries.
        # Give it a sentinel greater than every possible deciding sphere.
        far = n + 3
        own_c = cr[face][j] or far
        other_c = (cr[other][j] + 1) if cr[other][j] else far
        own_h = (hr[face][j] + 1) if hr[face][j] else far
        other_h = (hr[other][j] + 2) if hr[other][j] else far
        d = min(own_c, other_c, own_h, other_h)
        if d == far:
            return "r" if n == 3 else "s"
        if d == 1:
            back, forward = carbon[face][(j-1) % n], carbon[face][(j+1) % n]
        elif d < min(own_c, other_c, own_h):
            # Only the opposite H differs on this sphere. Every shortest
            # route to it uses the same rail direction and one rung.
            offset = d - 2
            back, forward = hydrogen[other][(j-offset) % n], hydrogen[other][(j+offset) % n]
        else:
            # The straight parent comes first. Compare its shallow C,C,H
            # row before using the continuing C to resolve a swapped pair.
            def row(direction):
                tip = (j + direction * d) % n
                parent = (j + direction * (d-1)) % n
                a, b = carbon[face][tip], carbon[other][parent]
                return max(a, b), min(a, b), hydrogen[face][parent], a

            back, forward = row(-1), row(1)
        return "R" if (back > forward) == (face == 0) else "S"

    return tuple("".join(letter(face, j) for j in range(n)) for face in (0, 1))
