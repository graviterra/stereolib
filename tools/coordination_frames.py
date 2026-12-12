"""Local SP/TB/OH frames for RDKit's ordinary, fully coordinated SMILES centers.

The returned sequence lists explicit neighbor indices in configuration-1 order.
For SP this is a walk around the square. For TB and OH its first and last
ports are axial, and the intervening ports run anticlockwise as viewed from
the first axis toward the center. Its choice of proper rotation is arbitrary.
"""

from functools import lru_cache
from itertools import combinations, permutations

from rdkit import Chem

_KINDS = {
    Chem.ChiralType.CHI_SQUAREPLANAR: "SP",
    Chem.ChiralType.CHI_TRIGONALBIPYRAMIDAL: "TB",
    Chem.ChiralType.CHI_OCTAHEDRAL: "OH",
}

# Zero-based incident-bond positions, by RDKit _chiralPermutation value 1..N.
# Representatives derived from RDKit Release_2025_09_6, GraphMol/
# NontetrahedralStereo.cpp, swap_*_table: begin at identity in state 1,
# visit transpositions (i,j) in lexicographic breadth-first order, and
# transpose those two values in the current representative. Only the first
# path to each state is needed because rotations preserve the frame.
_ROWS = {
    "SP": "0123 3120 1023",
    "TB": ("01234 41230 01243 31240 21430 01432 04231 14230 10234 10243 "
           "12034 12043 14032 10432 20134 20143 31204 30214 21043 21034"),
    "OH": ("012345 512340 012354 012435 120345 201345 012543 013245 250341 "
           "042315 310245 105342 402315 021345 102435 210345 102345 102354 "
           "312405 142305 412305 015342 103245 321045 052341 213045 315042 "
           "412035 240315 312045"),
}
_ORDERS = {k: tuple(tuple(map(int, row)) for row in rows.split()) for k, rows in _ROWS.items()}

# Integer coordinates; TB's second coordinate has a factor sqrt(3).
_SITES = {
    "SP": ((1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)),
    "TB": ((0, 0, 2), (2, 0, 0), (-1, 1, 0), (-1, -1, 0), (0, 0, -2)),
    "OH": ((0, 0, 1), (1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0), (0, 0, -1)),
}


def coordination_kind(atom: Chem.Atom) -> str:
    """Return SP, TB, or OH for the atom's parsed chiral tag."""
    try:
        return _KINDS[atom.GetChiralTag()]
    except KeyError:
        raise ValueError("expected an explicit SP, TB, or OH chiral tag") from None


def decode_coordination_frame(atom: Chem.Atom) -> tuple[int, ...]:
    """Read one local frame. Implicit/vacant slots and unknown orders are unsupported."""
    kind = coordination_kind(atom)
    orders = _ORDERS[kind]
    if atom.GetDegree() != len(orders[0]) or atom.GetTotalNumHs():
        raise ValueError(f"{kind} requires {len(orders[0])} explicit neighbors and no virtual H")
    if not atom.HasProp("_chiralPermutation"):
        raise ValueError(f"missing {kind} permutation")
    value = atom.GetUnsignedProp("_chiralPermutation")
    if not 1 <= value <= len(orders):
        raise ValueError(f"unknown {kind} permutation {value}")
    neighbors = tuple(a.GetIdx() for a in atom.GetNeighbors())
    return tuple(neighbors[i] for i in orders[value-1])


def _det(a: tuple, b: tuple, c: tuple) -> int:
    return sum(a[i] * (b[(i+1) % 3]*c[(i+2) % 3] - b[(i+2) % 3]*c[(i+1) % 3])
               for i in range(3))


@lru_cache(maxsize=3)
def proper_site_permutations(kind: str) -> tuple[tuple[int, ...], ...]:
    """Return index permutations realizable by spatial proper rotations of the template."""
    if kind not in _SITES:
        raise ValueError(f"unknown coordination geometry {kind!r}")
    sites = _SITES[kind]
    y_weight = 3 if kind == "TB" else 1
    gram = [[a[0]*b[0] + y_weight*a[1]*b[1] + a[2]*b[2] for b in sites] for a in sites]
    pairs = tuple(combinations(range(len(sites)), 2))
    # Every planar square isometry extends to a proper rotation in 3D.
    # On each full-span template the first three sites form a positive basis.
    return tuple(p for p in permutations(range(len(sites)))
                 if all(gram[i][j] == gram[p[i]][p[j]] for i, j in pairs)
                 and (kind == "SP" or _det(*(sites[i] for i in p[:3])) > 0))
