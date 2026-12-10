"""Which carbons of a regular n-prism have four distinct ligand orbits?

The two binary words record isotope marks around the carbon rails in the same
direction, with a rung between matching columns. Every carbon bears one H.
For n>=3 other than the cube, each rung belongs to two four-cycles and each
rail edge to one. Indeed, a four-cycle cannot lie in one rail and must use
exactly two rungs in adjacent columns to close in four steps. Thus
automorphisms preserve the rungs and induce a
dihedral permutation on their quotient n-cycle. Once the image of one top
vertex is chosen the rail edges force all images to stay in the chosen layer.
Every such dihedral action and optional simultaneous layer exchange exists.

A symmetry fixing an individual vertex must preserve both layers. Its one
possible exchange of the left and right rail neighbours is the reflection
i -> 2j-i through the vertex's column j. Consequently the entire decision
uses the word of ordered pairs of isotope labels. Its rotations form the
subgroup of multiples of its least period p. Two reflecting offsets differ
by a rotation, and composing a reflection with any surviving rotation gives
a reflection. If one offset a exists, all therefore equal a modulo p, and
exactly the columns satisfying 2j = a (mod p) retain the rail tie. Every
other vertex has three distinct carbon-carrier orbits and a hydrogen.
These are local graph-orbit distinctions for a specified isotope pattern.

If d = gcd(p,2) divides a, the congruence has d*n/p tied columns; otherwise
there are none. Zero marks leave every column tied. One mark leaves its own
column tied. Two marks suffice in every admitted size: mark top column 0 and
bottom column 1. Any common reflection would require a = 0 = 2 modulo n.
Thus the minimum number of marks for all sites to be strict is exactly two.
For even n, marking columns 0 and 1 in only the top layer has the single
vertical mirror i -> 1-i. It fixes no vertex while preserving the entire
isotope pattern, so the regular arrangement is achiral with all sites strict.
"""
from dataclasses import dataclass
from math import gcd


@dataclass(frozen=True)
class PrismSites:
    period: int
    reflection_residue: int | None
    tied_columns: tuple[int, ...]
    strict_columns: tuple[int, ...]

    @property
    def strict_sites(self):
        return 2 * len(self.strict_columns)


def _check_size(n):
    if type(n) is not int or n < 3 or n == 4:
        raise ValueError("Expected a prism size n >= 3 other than the cube (n = 4)")


def prism_isotope_sites(top, bottom):
    """Read two bit strings or sequences of zero/one values in cyclic order."""
    top, bottom = tuple(top), tuple(bottom)
    n = len(top)
    _check_size(n)
    if len(bottom) != n or any(bit not in (0, 1, "0", "1") for layer in (top, bottom) for bit in layer):
        raise ValueError("Expected equal-length rail words of binary isotope marks")
    word = bytes(2 * int(a) + int(b) for a, b in zip(top, bottom))
    period = (word * 2).find(word, 1)
    # reversed_word[t + i] = word[n - 1 - t - i] with indices modulo n.
    shift = (word[::-1] * 2).find(word)
    residue = (n - 1 - shift) % period if shift >= 0 else None
    tied, strict = [], []
    for j in range(n):
        (tied if (2 * j) % period == residue else strict).append(j)
    return PrismSites(period, residue, tuple(tied), tuple(strict))


def expected_strict_sites(n, q):
    """Expected strict sites for independent Bernoulli(q) carbon isotope marks.

    At a given column the unique possible exchange fixes gcd(n,2) columns.
    Across both layers its other positions make n - gcd(n,2) disjoint pairs.
    Each matches with probability q^2 + (1-q)^2. Linearity of expectation
    counts sites without assuming the different sites' tie events independent.
    Fraction inputs retain the exact rational answer.
    """
    _check_size(n)
    if not 0 <= q <= 1:
        raise ValueError("Expected an isotope-mark probability in [0,1]")
    return 2 * n * (1 - (q**2 + (1 - q)**2) ** (n - gcd(n, 2)))
