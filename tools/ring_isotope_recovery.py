"""CIP recovery with one ring carbon assigned mass 13 and all other carbons mass 12.

The uniform CHCl functions run in linear time. The tree interface uses the
saturated C/O/S monocycle domain from heterocycle_ring_recovery.
Locants in these functions are zero-based. '.' is an absence in strings.
"""

from itertools import product

from halocycloalkane_priority import Assignment


def _mark(n, site):
    if type(site) is not int or not 0 <= site < n:
        raise ValueError("Expected an in-range ring carbon index")


def _near(n, i, site):
    d = (site - i) % n
    return None if not d or 2*d == n else 2*d < n


def _pole(h, i):
    n = len(h)
    a, b = h[(i + 1) % n], h[(i - 1) % n]
    for d in range(2, n):
        p = h[(i + d) % n] == a
        q = h[(i - d) % n] == b
        if p != q:
            return "R" if (h[i] == "1") != p else "S"
    if a == b:
        return "r" if h[i] != a else "s"
    return "."


def tagged_chcl(hands, site=0):
    """Return the indexed marked descriptor string in the (prev,next,Cl,H) frame."""
    if not isinstance(hands, str) or len(hands) < 3 or set(hands) - {"0", "1"}:
        raise ValueError("Expected at least three binary hand digits")
    n = len(hands)
    _mark(n, site)
    letters = []
    for i, bit in enumerate(hands):
        pos = _near(n, i, site)
        letters.append(_pole(hands, i) if pos is None else
                       ("R" if (bit == "1") != pos else "S"))
    return "".join(letters)


def recover_chcl(labels, site=0):
    """Return every matching indexed hand word, including equivalent presentations.

    At most four candidates need checking. If two answers survive, they are
    related by a reflection that fixes the marked atom. An empty tuple means
    that the input sequence is impossible for the specified marked ring.
    """
    if not isinstance(labels, str) or len(labels) < 3 or set(labels) - set("RSrs."):
        raise ValueError("Expected a complete indexed descriptor word from RSrs.")
    n = len(labels)
    _mark(n, site)
    bits = ["0"]*n
    poles = []
    for i, v in enumerate(labels):
        pos = _near(n, i, site)
        if pos is None:
            poles.append(i)
        elif v not in ("R", "S"):
            return ()
        else:
            bits[i] = str(int((v == "R") != pos))
    recovered = []
    for choices in product("01", repeat=len(poles)):
        for i, c in zip(poles, choices, strict=True):
            bits[i] = c
        word = "".join(bits)
        if all(_pole(word, i) == labels[i] for i in poles):
            recovered.append(word)
    return tuple(recovered)


def tagged_branched(pairs, hands, site=0):
    """Compute the singly isotope-marked analogue of the unlabelled tree reader."""
    from heterocycle_ring_recovery import _sites, assignments

    pairs, hands = tuple(pairs), tuple(hands)
    n = len(pairs)
    _mark(n, site)
    zs, sides = _sites(pairs)
    if zs[site] != 6:
        raise ValueError("The 13C marker must be on a ring carbon")
    rows = assignments(pairs, hands)
    for i, row in enumerate(rows):
        pos = _near(n, i, site)
        if pos is None or hands[i] is None or row.rule == "1a":
            continue
        a, b = sides[i]
        # In a constitutional ring-direction tie the two ring ligands are
        # consecutive in priority. All side/ring crossings count in pairs.
        odd = pos ^ (a < b)
        d = (site - i) % n
        rows[i] = Assignment("R" if hands[i] != odd else "S", "2", min(d, n-d), pos)
    return rows


def recover_branched(pairs, labels, site=0):
    """Return valid indexed frames for observed labels on the marked carbon ring.

    Use None to specify an absent descriptor, and '.' for an inactive hand in
    results. All valid frames represent one marked molecular configuration.
    """
    from heterocycle_ring_recovery import _sites

    pairs, labels = tuple(pairs), tuple(labels)
    n = len(pairs)
    _mark(n, site)
    if n < 3 or len(labels) != n or any(v not in ("R", "S", "r", "s", None) for v in labels):
        raise ValueError("Expected one indexed descriptor or absence at every ring site")
    zs, sides = _sites(pairs)
    if zs[site] != 6:
        raise ValueError("The 13C marker must be on a ring carbon")
    hands = [False if p and p[0] != p[1] else None for p in sides]
    baseline = tagged_branched(pairs, hands, site)
    unknown = []
    for i, row in enumerate(baseline):
        if hands[i] is None:
            if labels[i] is not None:
                return ()
        elif row.rule in ("1a", "2"):
            if labels[i] not in ("R", "S"):
                return ()
            hands[i] = row.descriptor != labels[i]
        else:
            unknown.append(i)
    if len(unknown) > 2:
        raise RuntimeError("Expected at most two axial unknowns")
    result = []
    for choice in product((False, True), repeat=len(unknown)):
        for i, bit in zip(unknown, choice, strict=True):
            hands[i] = bit
        if not unknown or all(r.descriptor == v for r, v in
                              zip(tagged_branched(pairs, hands, site), labels, strict=True)):
            result.append("".join("." if h is None else str(int(h)) for h in hands))
    return tuple(result)


def from_marked_graph(mol):
    """Assign indexed ring descriptors directly on a supported RDKit isotopologue.

    Require exactly one 13C on the ring. All other carbons must have the same
    isotope annotation, either all 12C or all isotope-unspecified. Reject additional isotope labels. The graph reader
    requires fully specified local hands at distinct-side carbons.
    """
    from rdkit import Chem
    from heterocycle_ring_recovery import read_ring_frame

    if mol is None:
        raise ValueError("Expected an RDKit molecule")
    plain = Chem.Mol(mol)
    marks = []
    backgrounds = set()
    for atom in plain.GetAtoms():
        mass = atom.GetIsotope()
        if atom.GetAtomicNum() == 6 and mass in (0, 12, 13):
            if mass == 13:
                marks.append(atom.GetIdx())
            else:
                backgrounds.add(mass)
            atom.SetIsotope(0)
        elif mass:
            raise ValueError("Extra isotope label outside the single-13C domain")
    if len(backgrounds) > 1:
        raise ValueError("Do not mix explicit 12C and isotope-unspecified carbon backgrounds")
    ring, sites, hands = read_ring_frame(plain)
    if len(marks) != 1 or marks[0] not in ring:
        raise ValueError("Expected exactly one 13C on the ring")
    rows = tagged_branched(sites, hands, ring.index(marks[0]))
    return {i: row.descriptor for i, row in zip(ring, rows, strict=True)}


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--encode", help="numbered CHCl cyclic hand word in 0/1")
    group.add_argument("--decode", help="complete labelled descriptor string (use . for an absence)")
    parser.add_argument("--locant", type=int, default=1, help="one-based ring locant of carbon-13")
    options = parser.parse_args()
    if options.encode is not None:
        print(tagged_chcl(options.encode, options.locant - 1))
    else:
        words = recover_chcl(options.decode, options.locant - 1)
        if words:
            print(*words, sep="\n")
        else:
            print("No compatible marked configuration")
