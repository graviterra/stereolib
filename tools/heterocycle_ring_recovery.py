"""R/S and r/s for one saturated C/O/S cycle with constitutionally achiral pendants."""

from itertools import combinations, product

from branched_cycloalkane_stereo import DUPLICATE, TERMINALS, _letter
from colored_ring_recovery import Recovery
from halocycloalkane_priority import Assignment
from unicyclic_constitutional_priority import _combine


def _pendant_key(tree):
    stack = [(tree, False)]
    keys = []
    while stack:
        node, visited = stack.pop()
        if type(node) is int and node in TERMINALS:
            keys.append(((node,),))
        elif not isinstance(node, tuple) or len(node) not in (1, 3):
            raise ValueError(
                "A side group must be H, halogen or a one-child oxygen or three-child carbon"
            )
        elif visited:
            arity = len(node)
            children = keys[-arity:]
            del keys[-arity:]
            if len(set(children)) == 3:
                raise ValueError(
                    "Every pendant carbon needs two identical outward child trees"
                )
            keys.append(_combine(6 if arity == 3 else 8, children))
        else:
            stack.append((node, True))
            stack.extend((v, False) for v in node)
    return keys[0]


def _sites(sites):
    zs, sides = [], []
    for site in sites:
        if type(site) is int and site in (8, 16):
            zs.append(site)
            sides.append(())
        elif isinstance(site, (tuple, list)) and len(site) == 2:
            zs.append(6)
            sides.append(tuple(map(_pendant_key, site)))
        else:
            raise ValueError("Expected two carbon pendants or an O/S ring linker")
    if len(zs) < 3:
        raise ValueError("Expected at least three ring sites")
    return zs, sides


def assignments(sites, clockwise):
    """Assign cyclic frame (previous, next, first side, second side) parities."""
    zs, sides = _sites(sites)
    h = tuple(clockwise)
    n = len(zs)
    if len(h) != n:
        raise ValueError("One parity entry per ring site is required")
    for pair, hand in zip(sides, h):
        if (
            (not pair or pair[0] == pair[1]) != (hand is None)
            or hand is not None
            and type(hand) is not bool
        ):
            raise ValueError(
                "Supply a boolean parity exactly at distinct-side ring sites"
            )

    out = []
    for i, hand in enumerate(h):
        if hand is None:
            out.append(
                Assignment(
                    None, "linker" if not sides[i] else "identical sides", None, None
                )
            )
            continue

        # Positions along the unrolled path are -n through n with focus at 0.
        # Left and right keys at position t exclude the occurrence at t.
        def walks(start, step, focus):
            k = DUPLICATE
            table = {}
            for t in range(start, -start + step, step):
                table[t] = k
                k = _combine(zs[(focus + t) % n], [k, *sides[(focus + t) % n]])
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


def read_ring_frame(mol):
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
    if len(Chem.GetMolFrags(source)) != 1 or any(
        b.HasQuery() or b.GetIsAromatic() or b.GetBondType() != Chem.BondType.SINGLE
        for b in source.GetBonds()
    ):
        raise ValueError("Expected one connected molecule with ordinary single bonds")
    Chem.SanitizeMol(source)
    m = Chem.AddHs(source)
    for a in m.GetAtoms():
        z = a.GetAtomicNum()
        if (
            a.HasQuery()
            or a.GetFormalCharge()
            or a.GetIsotope()
            or a.GetIsAromatic()
            or a.GetNumRadicalElectrons()
            or z not in TERMINALS | {6, 8, 16}
            or a.GetDegree() != (4 if z == 6 else 2 if z in (8, 16) else 1)
            or (z == 16 and a.GetIdx() not in ring)
        ):
            raise ValueError(
                "Expected unlabelled neutral saturated C/O, ring S and terminals"
            )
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
            if atom.GetAtomicNum() not in (6, 8):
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
        if atom.GetAtomicNum() in (8, 16):
            if atom.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED:
                raise ValueError("Ring linkers cannot have specified geometry")
            pairs.append(atom.GetAtomicNum())
            hands.append(None)
            continue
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
        else:
            raise ValueError(
                "A distinct-side ring atom needs specified tetrahedral geometry"
            )
    return ring, pairs, hands


def assign_ring_descriptors(mol):
    """Return descriptors by original ring atom index for a fully marked RDKit graph."""
    ring, pairs, hands = read_ring_frame(mol)
    return {
        v: a.descriptor for v, a in zip(ring, assignments(pairs, hands), strict=True)
    }


def recover(pairs, descriptors):
    """Recover signed molecular classes matching all indexed R/S/r/s/None entries.

    None is an observed absence of a descriptor. Constitutionally equal pendants
    may be supplied in any child order. Distinct pendants may be supplied in
    either order, including different orders at symmetry-related sites.
    """
    pairs, target = tuple(pairs), tuple(descriptors)
    n = len(pairs)
    if (
        n < 3
        or len(target) != n
        or any(x not in ("R", "S", "r", "s", None) for x in target)
    ):
        raise ValueError("Expected two pendants and one indexed descriptor per site")
    zs, sides = _sites(pairs)
    colors = [(z, tuple(sorted(p))) for z, p in zip(zs, sides)]
    h = [None if not p or p[0] == p[1] else False for p in sides]
    baseline = assignments(pairs, h)
    tied = tuple(
        i for i, row in enumerate(baseline) if h[i] is not None and row.rule != "1a"
    )
    for i, row in enumerate(baseline):
        if h[i] is None:
            if target[i] is not None:
                return Recovery((), tied, 0)
        elif row.rule == "1a":
            if target[i] not in ("R", "S"):
                return Recovery((), tied, 0)
            h[i] = target[i] != row.descriptor

    # Each destination j reads source (offset + step*j) % n. A reflection
    # swaps the two ring slots. An opposite side ordering swaps the other two.
    actions = []
    for step in (1, -1):
        for offset in range(n):
            indices = [(offset + step * j) % n for j in range(n)]
            if all(colors[i] == colors[j] for j, i in enumerate(indices)):
                actions.append(
                    [
                        (i, (step < 0) ^ (sides[i] != sides[j]))
                        for j, i in enumerate(indices)
                    ]
                )

    classes = set()
    for choices in product((False, True), repeat=len(tied)):
        for i, choice in zip(tied, choices):
            h[i] = choice
        if tied and tuple(r.descriptor for r in assignments(pairs, h)) != target:
            continue
        classes.add(
            min(
                "".join(
                    "." if h[i] is None else str(int(h[i] ^ flip)) for i, flip in action
                )
                for action in actions
            )
        )
    return Recovery(tuple(sorted(classes)), tied, 2 ** len(tied))
