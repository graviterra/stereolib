"""Read convex outward-H cubane with independently specified C and H isotopes.

Supply two four-membered squares in the same counterclockwise index order
viewed from positive z, with the first square below the second. Each hydrogen
has the index of its attached carbon. A raw mass number of zero denotes an
unspecified isotope. The result is a pair of four-character descriptor words.
"""


def _ranks(word, natural):
    masses = tuple(word)
    if len(masses) != 4 or any(type(m) is not int or m < 0 for m in masses):
        raise ValueError("Expected four nonnegative integer mass numbers per cube layer")
    return tuple(2 * m if m else natural for m in masses)


def _site(carbons, hydrogens, level, column):
    neighbours = ((level, (column - 1) % 4), (level, (column + 1) % 4), (1 - level, column))
    # The competing arms share a distance-two carbon. Removing it from
    # the sorted carbon row leaves the far carbon of the *other* axis.
    # The H on the entry is last in that shallow row. On a remaining tie,
    # only the hydrogens of the two unshared distance-two carbons differ.
    codes = [(carbons[k][j], -carbons[1-k][(j+2) % 4],
              hydrogens[k][j], -hydrogens[1-k][(j+2) % 4]) for k, j in neighbours]
    distinct = set(codes)
    if len(distinct) == 1:
        return "-"
    if len(distinct) == 2:
        repeated, = (code for code in distinct if codes.count(code) == 2)
        single, = distinct - {repeated}
        # Reroot at either repeated entry. Of its two continuing carbons,
        # the one opposite the other repeated entry gives r when senior.
        # Its near and far comparisons exchange roles in the rerooted tree.
        def retained(code):
            near_c, neg_far_c, near_h, neg_far_h = code
            return -neg_far_c, -near_c, -neg_far_h, -near_h
        return "r" if retained(repeated) > retained(single) else "s"
    order = sorted(range(3), key=codes.__getitem__, reverse=True)
    odd = sum(a > b for i, a in enumerate(order) for b in order[i+1:]) % 2
    return "R" if odd == level else "S"


def cube_joint_descriptors(lower_c, upper_c, lower_h, upper_h):
    """Return indexed descriptors for four cubane C/H mass-number words.

    Unspecified carbon ranks between 12C and 13C, unspecified hydrogen
    between 1H and 2H. Nuclide existence is not checked.
    """
    carbons = (_ranks(lower_c, 25), _ranks(upper_c, 25))
    hydrogens = (_ranks(lower_h, 3), _ranks(upper_h, 3))
    return tuple("".join(_site(carbons, hydrogens, k, j) for j in range(4)) for k in (0, 1))
