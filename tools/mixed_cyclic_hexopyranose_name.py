"""Generate substitutive names for single-cycle O-linked aldohexopyranoses.

slots[i] is the hydroxyl on residue i that receives the link from i-1.
words[i] gives absolute R/S at C1..C5 on that linked residue. All residues
have ordinary isotope composition, and their only substituents apart from
the glycosidic bonds are hydroxyls. Input order follows the donor arrows.
"""

from argparse import ArgumentParser
from collections.abc import Sequence

from cyclic_glucan_name import numeric_term

# Long path from the accepting ring carbon to C1; bridge interior in the
# same direction. 7 is ring O5, 8 is the exocyclic glycosidic O1. At O6
# the incoming link first crosses C6 on its way to the ring carbon C5.
PATHS = {
    2: ((2, 3, 4, 5, 7, 1), ()),
    3: ((3, 4, 5, 7, 1), (2,)),
    4: ((4, 5, 7, 1), (3, 2)),
    6: ((5, 4, 3, 2, 1), (7,)),
}


def mixed_cycle_name(slots: Sequence[int], words: Sequence[str]) -> str:
    n = len(slots)
    parent_size = 7 * n + slots.count(6)
    if n < 2 or any(s not in PATHS for s in slots) or parent_size > 9999:
        raise ValueError(
            "Supply at least two acceptor locants from 2, 3, 4 and 6, "
            "with at most 9999 ring atoms."
        )
    if len(words) != n or any(
        not isinstance(w, str) or len(w) != 5 or set(w) - set("RS") for w in words
    ):
        raise ValueError("Each residue requires one five-letter C1..C5 R/S word.")

    perimeter = []
    bridges = []
    for i, slot in enumerate(slots):
        path, off_ring = PATHS[slot]
        if slot == 6:
            perimeter.append((i, 6))
        perimeter.extend((i, atom) for atom in (*path, 8))
        bridges.append(((i, path[0]), (i, 1), [(i, atom) for atom in off_ring]))
    positions = {atom: pos for pos, atom in enumerate(perimeter)}
    length = len(perimeter)
    longest = max(len(b[2]) for b in bridges)
    best = None
    for i, (entry, donor, interior) in enumerate(bridges):
        if len(interior) != longest:
            continue
        path_size = len(PATHS[slots[i]][0])
        principal = (length - path_size, path_size - 2, longest)
        for start, step in ((entry, -1), (donor, 1)):
            frame = [
                perimeter[(positions[start] + j * step) % length] for j in range(length)
            ]
            loc = {atom: j for j, atom in enumerate(frame, 1)}
            frame.extend(interior if start == entry else reversed(interior))
            secondary = []
            for j, (a, b, inside) in enumerate(bridges):
                if j == i:
                    continue
                lo, hi = sorted((loc[a], loc[b]))
                secondary.append(
                    (len(inside), lo, hi, inside if loc[a] == hi else inside[::-1])
                )
            # The citation order and the order that assigns atom numbers differ.
            for _, _, _, atoms in sorted(secondary, key=lambda s: -s[2]):
                frame.extend(atoms)
            superscripts = sorted(((-d, lo, hi) for d, lo, hi, _ in secondary))
            oxy = tuple(j for j, (_, a) in enumerate(frame, 1) if a in (7, 8))
            alcohol = tuple(
                j
                for j, (r, a) in enumerate(frame, 1)
                if a in (2, 3, 4) and a != slots[r]
            )
            hydroxymethyl = tuple(
                j for j, (r, a) in enumerate(frame, 1) if a == 5 and slots[r] != 6
            )
            stereo = tuple(
                (j, words[r][a - 1]) for j, (r, a) in enumerate(frame, 1) if 1 <= a <= 5
            )
            key = (
                principal[0],
                sorted(k for _, lo, hi in superscripts for k in (lo, hi)),
                superscripts,
                oxy,
                alcohol,
                hydroxymethyl,
                stereo,
            )
            if best is None or key < best[0]:
                best = (
                    key,
                    principal,
                    superscripts,
                    oxy,
                    alcohol,
                    hydroxymethyl,
                    stereo,
                )

    assert best is not None
    _, principal, secondary, oxy, alcohol, hydroxymethyl, stereo = best
    alkane = numeric_term(parent_size)[:-1] + "ane"
    bridges_text = ".".join(str(x) for x in principal)
    bridges_text += "".join(f".{-minus}^{lo},{hi}" for minus, lo, hi in secondary)
    stereo_text = ",".join(f"{j}{letter}" for j, letter in stereo)

    def locants(numbers):
        return ",".join(map(str, numbers))

    prefix = ""
    if hydroxymethyl:
        count = len(hydroxymethyl)
        multiplier = {1: "", 2: "bis", 3: "tris"}.get(
            count, numeric_term(count) + "kis"
        )
        prefix = f"{locants(hydroxymethyl)}-{multiplier}(hydroxymethyl)-"
    return (
        f"({stereo_text})-{prefix}{locants(oxy)}-{numeric_term(len(oxy))}oxa"
        f"{numeric_term(n + 1)}cyclo[{bridges_text}]{alkane}-{locants(alcohol)}-"
        f"{numeric_term(len(alcohol)).removesuffix('a')}ol"
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "slots", help="incoming acceptor locants in donor direction, e.g. 2346"
    )
    parser.add_argument("words", nargs="+", help="one absolute C1..C5 word per residue")
    args = parser.parse_args()
    try:
        print(mixed_cycle_name(tuple(map(int, args.slots)), args.words))
    except ValueError as error:
        parser.exit(2, f"{error}\n")
