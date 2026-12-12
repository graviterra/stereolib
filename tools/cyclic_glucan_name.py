"""Substitutive von Baeyer names for directed, unbranched (1→4) hexopyranose cycles.

Residue i donates to residue (i+1) mod n. Each C1–C5 has one implicit H.
Numbering follows IUPAC P-23.2 and applies the low heteroatom locant rule
of P-23.3. The spelling uses ASCII caret superscripts for secondary bridges.
The largest named parent has 7n ≤ 9999 skeletal atoms. No preferred-name claim is made.
"""

from argparse import ArgumentParser
from collections.abc import Sequence

from glucopyranose_tree_cip import network_descriptors

MAX_NUMERIC_TERM = 9999
MAX_RESIDUES = MAX_NUMERIC_TERM // 7
UNITS = ("", "hen", "do", "tri", "tetra", "penta", "hexa", "hepta", "octa", "nona")
TENS = (
    "",
    "deca",
    "icosa",
    "triaconta",
    "tetraconta",
    "pentaconta",
    "hexaconta",
    "heptaconta",
    "octaconta",
    "nonaconta",
)


HUNDREDS = (
    "",
    "hecta",
    "dicta",
    "tricta",
    "tetracta",
    "pentacta",
    "hexacta",
    "heptacta",
    "octacta",
    "nonacta",
)
THOUSANDS = (
    "",
    "kilia",
    "dilia",
    "trilia",
    "tetralia",
    "pentalia",
    "hexalia",
    "heptalia",
    "octalia",
    "nonalia",
)


def numeric_term(k: int) -> str:
    """Return the P-14.2 basic numerical term for a count from 1 through 9999."""
    if not 1 <= k <= MAX_NUMERIC_TERM:
        raise ValueError("Numerical terms are supported for counts 1–9999.")
    if k in (1, 2):
        return ("mono", "di")[k - 1]
    thousands, rest = divmod(k, 1000)
    hundreds, remainder = divmod(rest, 100)
    tens, units = divmod(remainder, 10)
    decade = TENS[tens]
    if tens == 2 and units >= 2:
        decade = "cosa"  # Elide the initial i of icosa after a vowel.
    prefix = "undeca" if remainder == 11 else UNITS[units] + decade
    return prefix + HUNDREDS[hundreds] + THOUSANDS[thousands]


def parent_numbering(n: int, first: int = 0) -> tuple[tuple[int, str], ...]:
    """Return the residue and its atom at each successive parent locant, starting at 1."""
    if not 2 <= n <= MAX_RESIDUES or not 0 <= first < n:
        raise ValueError(
            f"Numbering requires 2–{MAX_RESIDUES} residues and a valid first residue."
        )
    perimeter = []
    for k in range(n):
        r = (first - k) % n
        donor = (r - 1) % n
        perimeter.extend(
            ((r, "C4"), (donor, "O1"), (donor, "C1"), (donor, "O5"), (donor, "C5"))
        )
    # First the main bridge from C4 (locant 1), then independent secondary
    # bridges starting at the highest numbered C4, in descending locant order.
    bridges = [((first + k) % n, atom) for k in range(n) for atom in ("C3", "C2")]
    return tuple(perimeter + bridges)


def _locants(values: Sequence[int]) -> str:
    return ",".join(map(str, values))


def cyclic_hexopyranose_name(words: Sequence[str]) -> str:
    """Name an O4 cycle from absolute C1..C5 descriptors in donor-to-acceptor order."""
    n = len(words)
    if not 2 <= n <= MAX_RESIDUES or any(
        len(w) != 5 or set(w) - {"R", "S"} for w in words
    ):
        raise ValueError(f"Supply 2–{MAX_RESIDUES} five-letter C1..C5 R/S words.")

    # Placing every O5 on the perimeter gives its lowest possible locant.
    # Starting at C4 puts the second heteroatom at 4 (at 5 from C1).
    # Rotations retain all constitutional locants. Select the least R/S sequence.
    def stereo(frame: tuple[tuple[int, str], ...]) -> tuple[str, ...]:
        return tuple(
            words[r][int(atom[1]) - 1] for r, atom in frame if atom.startswith("C")
        )

    frames = (parent_numbering(n, first) for first in range(n))
    frame = min(frames, key=stereo)
    chiral = ",".join(
        f"{i}{words[r][int(atom[1]) - 1]}"
        for i, (r, atom) in enumerate(frame, 1)
        if atom.startswith("C")
    )
    oxy = _locants([i for i, (_, atom) in enumerate(frame, 1) if atom.startswith("O")])
    methyl = _locants([i for i, (_, atom) in enumerate(frame, 1) if atom == "C5"])
    ol = _locants(list(range(5 * n + 1, 7 * n + 1)))
    secondary = "".join(f".2^{i},{i + 3}" for i in range(3, 5 * n - 2, 5))
    bridges = f"[{5 * n - 4}.2.2{secondary}]"
    complex_multiplier = {2: "bis", 3: "tris"}.get(n, numeric_term(n) + "kis")
    return (
        f"({chiral})-{methyl}-{complex_multiplier}(hydroxymethyl)-"
        f"{oxy}-{numeric_term(2 * n)}oxa{numeric_term(n + 1)}cyclo{bridges}{numeric_term(7 * n)[:-1]}ane-"
        f"{ol}-{numeric_term(2 * n).removesuffix('a')}ol"
    )


def cyclic_glucan_name(hands: str, anomers: str) -> str:
    """Name a cycle of alpha/beta D/L glucose from aligned D/L and a/b strings."""
    n = len(hands)
    if (
        not 2 <= n <= MAX_RESIDUES
        or len(anomers) != n
        or set(hands) - {"D", "L"}
        or set(anomers) - {"a", "b"}
    ):
        raise ValueError(f"Supply 2–{MAX_RESIDUES} aligned D/L and a/b letters.")
    inversions = [
        (i, c)
        for i, (hand, anomer) in enumerate(zip(hands, anomers, strict=True))
        for c in range(1, 6)
        if (hand == "L") != (c == 1 and anomer == "b")
    ]
    edges = [(i, (i + 1) % n, 4) for i in range(n)]
    return cyclic_hexopyranose_name(network_descriptors(n, edges, inversions))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("hands", help="D/L letters in donor-to-acceptor order")
    parser.add_argument("anomers", help="one a/b letter per residue")
    args = parser.parse_args()
    print(cyclic_glucan_name(args.hands, args.anomers))
