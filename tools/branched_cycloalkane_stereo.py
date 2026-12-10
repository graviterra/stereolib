"""R/S and r/s for one saturated carbon cycle with constitutionally achiral pendants."""

from itertools import combinations

from halocycloalkane_priority import Assignment
from unicyclic_constitutional_priority import _combine, _graph

TERMINALS = frozenset((1, 9, 17, 35, 53))
DUPLICATE = ((6,), (0, 0, 0))


def _pendant_key(tree):
    stack = [(tree, False)]
    keys = []
    while stack:
        node, visited = stack.pop()
        if type(node) is int and node in TERMINALS:
            keys.append(((node,),))
        elif not isinstance(node, tuple) or len(node) != 3:
            raise ValueError("A side group must be H, halogen or a three-child carbon")
        elif visited:
            children = keys[-3:]
            del keys[-3:]
            if len(set(children)) == 3:
                raise ValueError(
                    "Every pendant carbon needs two identical outward child trees"
                )
            keys.append(_combine(6, children))
        else:
            stack.append((node, True))
            stack.extend((v, False) for v in node)
    return keys[0]


def _letter(keys, hand):
    # The sign of the permutation to decreasing rank in the input frame.
    odd = sum(a < b for a, b in combinations(keys, 2)) % 2
    return "R" if hand != odd else "S"


def assignments(pairs, clockwise):
    """Use frame (previous ring atom, next ring atom, first side, second side).

    A side is 1/9/17/35/53 or a tuple of three sides representing carbon.
    Supply None at equal-side sites and a boolean parity at every other site.
    """
    pairs, h = tuple(pairs), tuple(clockwise)
    n = len(pairs)
    if (
        n < 3
        or len(h) != n
        or any(not isinstance(p, (tuple, list)) or len(p) != 2 for p in pairs)
    ):
        raise ValueError("Expected two side groups and one parity entry per ring site")
    sides = [tuple(_pendant_key(t) for t in p) for p in pairs]
    for (a, b), hand in zip(sides, h):
        if hand is not None if a == b else type(hand) is not bool:
            raise ValueError(
                "Supply a boolean parity exactly at distinct-side ring sites"
            )

    out = []
    for i, hand in enumerate(h):
        if hand is None:
            out.append(Assignment(None, "identical sides", None, None))
            continue

        # Positions along the unrolled path are -n through n with focus at 0.
        # Left and right keys at position t exclude the occurrence at t.
        def walks(start, step, focus):
            k = DUPLICATE
            table = {}
            for t in range(start, -start + step, step):
                table[t] = k
                k = _combine(6, [k, *sides[(focus + t) % n]])
            return table

        left = walks(1 - n, 1, i)
        right = walks(n - 1, -1, i)
        a, b = sides[i]
        if left[0] != right[0]:
            out.append(
                Assignment(
                    _letter((left[0], right[0], a, b), hand),
                    "1a",
                    None,
                    right[0] > left[0],
                )
            )
            continue

        def auxiliary(t, focus, left_keys, right_keys):
            j = (focus + t) % n
            return _letter((left_keys[t], right_keys[t], *sides[j]), h[j])

        reference = None
        for d in range(1, n):
            if h[(i + d) % n] is None:
                continue
            plus, minus = auxiliary(d, i, left, right), auxiliary(-d, i, left, right)
            if reference is None:
                reference = plus, minus, d
            elif (plus == reference[0]) != (minus == reference[1]):
                rule, distance, pos = "4b", d, plus == reference[0]
                break
        else:
            if reference is None or reference[0] == reference[1]:
                out.append(Assignment(None, "tie", None, None))
                continue
            rule, distance, pos = "5", reference[2], reference[0] == "R"
        # Preserve all primary ranks and break only the tie between ring arms.
        code = _letter(
            ((left[0], not pos), (right[0], pos), (a, False), (b, False)), hand
        )
        out.append(
            Assignment(code.lower() if rule == "5" else code, rule, distance, pos)
        )
    return out


def _read_ring_frame(mol, *, allow_missing):
    """Validate an RDKit graph and read its side trees and cyclic-frame parities."""
    from rdkit import Chem

    if mol is None:
        raise ValueError("Expected a connected saturated monocycle")
    source = Chem.Mol(mol)
    if any(
        group.GetGroupType() != Chem.StereoGroupType.STEREO_ABSOLUTE
        for group in source.GetStereoGroups()
    ):
        raise ValueError("Only absolute stereochemistry is supported")
    cw, ccw = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW
    if any(
        atom.GetChiralTag() not in (cw, ccw, Chem.ChiralType.CHI_UNSPECIFIED)
        for atom in source.GetAtoms()
    ):
        raise ValueError("Only tetrahedral atom stereochemistry is supported")
    if any(b.GetStereo() != Chem.BondStereo.STEREONONE for b in source.GetBonds()):
        raise ValueError("Bond stereochemistry is outside this tetrahedral domain")
    rings = Chem.GetSymmSSSR(source)
    if len(rings) != 1:
        raise ValueError("Expected exactly one cycle")
    ring = tuple(rings[0])
    m = _graph(source, ring[0])  # Hydrogens become explicit in a copy.
    ring_set = set(ring)
    for atom in m.GetAtoms():
        if (
            atom.GetIdx() not in ring_set
            and atom.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
        ):
            raise ValueError("Pendant atoms must have unspecified geometry")

    def tree(parent, child):
        stack = [(parent, child, False)]
        result = {}
        while stack:
            p, v, visited = stack.pop()
            atom = m.GetAtomWithIdx(v)
            kids = [a.GetIdx() for a in atom.GetNeighbors() if a.GetIdx() != p]
            if atom.GetAtomicNum() != 6:
                result[v] = atom.GetAtomicNum()
            elif visited:
                result[v] = tuple(result.pop(k) for k in kids)
            else:
                stack.append((p, v, True))
                stack.extend((v, k, False) for k in kids)
        return result[child]

    pairs, hands = [], []
    for i, v in enumerate(ring):
        atom = m.GetAtomWithIdx(v)
        neighbors = [a.GetIdx() for a in atom.GetNeighbors()]
        external = [k for k in neighbors if k not in ring_set]
        pair = tuple(tree(v, k) for k in external)
        pairs.append(pair)
        tag = atom.GetChiralTag()
        if _pendant_key(pair[0]) == _pendant_key(pair[1]):
            hands.append(None)
        elif tag in (cw, ccw):
            order = [
                neighbors.index(k)
                for k in (ring[i - 1], ring[(i + 1) % len(ring)], *external)
            ]
            odd = sum(a > b for a, b in combinations(order, 2)) % 2
            hands.append(bool((tag == cw) != odd))
        elif allow_missing and tag == Chem.ChiralType.CHI_UNSPECIFIED:
            hands.append(None)
        else:
            raise ValueError(
                "A distinct-side ring atom needs specified tetrahedral geometry"
            )
    return ring, pairs, hands


def assign_ring_descriptors(mol):
    """Return descriptors by original ring atom index for a fully marked RDKit graph."""
    ring, pairs, hands = _read_ring_frame(mol, allow_missing=False)
    return {
        v: a.descriptor for v, a in zip(ring, assignments(pairs, hands), strict=True)
    }
