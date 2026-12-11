"""Assign every carbon on a convex, outward-H carbon prism from two isotope words.

Read both cyclic words counterclockwise viewed from positive z, with the first
layer at negative z. The i-th carbons on the two layers are joined by a rung.
A 1 marks carbon-13; a 0 leaves carbon unspecified. Mass-number words can
also specify the carbon and attached hydrogen at every site. Returned characters are
R, S, r, s or '-' (no assignment). This algorithm uses no occurrence trees.
It takes O(n) time and O(n) space. It applies to the
specified frame at each vertex and the retained-target CIP convention.
"""
import argparse
from array import array


def _cube_site(layers, level, j):
    # Reference order is (backward rail, forward rail, rung, H). The opposite
    # of corner (level,j) is (1-level,j+2) on the four-membered cycle.
    neighbours = ((level, (j-1) % 4), (level, (j+1) % 4), (1-level, j))
    codes = [(layers[k][i], layers[1-k][(i+2) % 4]) for k, i in neighbours]
    unique = set(codes)
    if len(unique) == 1:
        return "-"
    if len(unique) == 2:
        repeated, = (c for c in unique if codes.count(c) == 2)
        single, = unique - {repeated}
        return "r" if (repeated[1], -repeated[0]) > (single[1], -single[0]) else "s"
    order = sorted(range(3), key=lambda i: (-codes[i][0], codes[i][1]))
    odd = sum(a > b for i, a in enumerate(order) for b in order[i+1:]) % 2
    return "R" if odd == level else "S"


def _first_asymmetries(word):
    """First unequal offset about each cyclic column, or zero for a reflection.

    Manacher's odd palindrome radii include their centre. A radius of k
    therefore means the first unequal bits lie k steps away. Three copies
    keep the entire relevant neighbourhood of every middle-copy centre
    within the array.
    """
    n = len(word)
    repeated = word * 3
    radii = array("l", [0]) * len(repeated)
    left, right = 0, -1
    for i in range(len(repeated)):
        radius = 1 if i > right else min(radii[left + right - i], right - i + 1)
        while (i-radius >= 0 and i+radius < len(repeated)
               and repeated[i-radius] == repeated[i+radius]):
            radius += 1
        radii[i] = radius
        if i + radius - 1 > right:
            left, right = i - radius + 1, i + radius - 1
    limit = (n-1)//2
    return [r if r <= limit else 0 for r in radii[n:2*n]]


def _rail_site(layers, radii, level, j):
    n = len(layers[0])
    own, across = radii[level][j], radii[1-level][j]
    if not own and not across:
        return "r" if n == 3 else "s"
    # At a simultaneous difference the shallow sibling mass row is read
    # before its recursively ordered row (own-layer carbon first).
    if across and own == across+1:
        def row(direction):
            u = layers[level][(j+direction*own) % n]
            v = layers[1-level][(j+direction*across) % n]
            return max(u, v), min(u, v), u
        back, forward = row(-1), row(1)
    elif own and (not across or own < across+1):
        word, offset = layers[level], own
        back, forward = word[(j-offset) % n], word[(j+offset) % n]
    else:
        word, offset = layers[1-level], across
        back, forward = word[(j-offset) % n], word[(j+offset) % n]
    # A senior backward rail preserves the reference hand. Moving the rung
    # ahead of both rails in a triangle is even.
    return "R" if (back > forward) == (level == 0) else "S"


def prism_descriptors(lower, upper):
    """Return two indexed descriptor strings; inputs are equal-length binary words."""
    layers = (tuple(lower), tuple(upper))
    if any(bit not in (0, 1, "0", "1") for layer in layers for bit in layer):
        raise ValueError("Expected two binary isotope words of equal length at least three")
    return _descriptor_words(tuple(tuple(map(int, layer)) for layer in layers))


def prism_mass_descriptors(lower, upper):
    """Read carbon mass numbers (0 = unspecified) on two outward-H prism layers.

    Among isotopes of carbon the nuclides are ordered by mass number. The
    natural atomic weight lies strictly between the masses of 12C and 13C.
    This interface takes nuclide numbers as given, without checking existence.
    """
    def ranks(layer):
        result = []
        for mass in layer:
            if type(mass) is not int or mass < 0:
                raise ValueError("Expected carbon mass numbers, with 0 for natural carbon")
            result.append(2*mass if mass else 25)
        return tuple(result)
    return _descriptor_words((ranks(lower), ranks(upper)))


def prism_joint_mass_descriptors(lower_c, upper_c, lower_h, upper_h):
    """Assign all prism sites from four aligned mass-number words (0 = natural).

    Hydrogen entries describe the outward H on the corresponding carbon.
    All prism lengths starting at three are supported, including cubane.
    """
    lower_c = tuple(lower_c)
    if len(lower_c) == 4:
        if __package__:
            from .cube_joint_isotopes import cube_joint_descriptors
        else:
            from cube_joint_isotopes import cube_joint_descriptors
        return cube_joint_descriptors(lower_c, upper_c, lower_h, upper_h)
    if __package__:
        from .prism_joint_isotopes import joint_prism_descriptors
    else:
        from prism_joint_isotopes import joint_prism_descriptors
    return joint_prism_descriptors(lower_c, upper_c, lower_h, upper_h)


def _descriptor_words(layers):
    n = len(layers[0])
    if n < 3 or n != len(layers[1]):
        raise ValueError("Expected two isotope words of equal length at least three")
    if n == 4:
        return tuple("".join(_cube_site(layers, level, j) for j in range(n)) for level in (0, 1))
    radii = tuple(_first_asymmetries(word) for word in layers)
    return tuple("".join(_rail_site(layers, radii, level, j) for j in range(n)) for level in (0, 1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lower", help="lower-layer isotope bits")
    parser.add_argument("upper", help="upper-layer isotope bits in the same cyclic direction")
    parser.add_argument("--mass-numbers", action="store_true",
                        help="read comma-separated carbon mass numbers (0 for natural carbon)")
    parser.add_argument("--hydrogen-masses", nargs=2, metavar=("LOWER", "UPPER"),
                        help="two comma-separated outward-H mass words (0 for natural H)")
    args = parser.parse_args()
    try:
        if args.hydrogen_masses:
            if args.mass_numbers:
                carbon = [tuple(map(int, w.split(","))) for w in (args.lower, args.upper)]
            else:
                if any(b not in "01" for w in (args.lower, args.upper) for b in w):
                    parser.error("expected binary carbon words or --mass-numbers")
                carbon = [tuple(13 if b == "1" else 0 for b in w) for w in (args.lower, args.upper)]
            hydrogen = [tuple(map(int, w.split(","))) for w in args.hydrogen_masses]
            words = prism_joint_mass_descriptors(*carbon, *hydrogen)
        elif args.mass_numbers:
            words = prism_mass_descriptors(*(map(int, layer.split(",")) for layer in (args.lower, args.upper)))
        else:
            words = prism_descriptors(args.lower, args.upper)
        for word in words:
            print(word)
    except ValueError as exc:
        parser.error(str(exc))
