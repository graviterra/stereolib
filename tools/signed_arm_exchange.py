"""Check atom-permutation witnesses for equal ligands at a carbon double bond.

Atom indices refer to a connected, sanitized RDKit molecule with all H atoms
explicit. The comparison omits the geometry of the focus bond itself. A
successful witness fixes the opposite component pointwise and preserves each
specified tetrahedral frame, including the parity of the neighbor permutation.
"""

from collections.abc import Sequence
from itertools import combinations

from rdkit import Chem

_CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
_CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
_UNSET = Chem.ChiralType.CHI_UNSPECIFIED
_DEGREE = {1: 1, 5: 3, 6: 4, 7: 3, 8: 2, 9: 1, 16: 2, 17: 1, 35: 1, 53: 1}


def supported_axis_drawing(mol, axis):
    """Allow only normalized single bonds and the focus alkene's carrier marks."""
    root, partner = axis.GetBeginAtomIdx(), axis.GetEndAtomIdx()
    slopes = {root: {}, partner: {}}
    for b in mol.GetBonds():
        if b.HasQuery() or b.GetIsAromatic():
            return False
        direction = b.GetBondDir()
        if b.GetIdx() == axis.GetIdx():
            if direction not in (Chem.BondDir.NONE, Chem.BondDir.EITHERDOUBLE):
                return False
            if direction == Chem.BondDir.EITHERDOUBLE and axis.GetStereo() not in (
                Chem.BondStereo.STEREONONE, Chem.BondStereo.STEREOANY
            ):
                return False
            continue
        if (
            b.GetBondType() != Chem.BondType.SINGLE
            or b.GetStereo() != Chem.BondStereo.STEREONONE
        ):
            return False
        # Only the focus carrier directions are dispensable. Other drawing
        # stereo must already have been normalized to tetrahedral atom tags.
        if direction != Chem.BondDir.NONE and not (
            direction in (Chem.BondDir.ENDUPRIGHT, Chem.BondDir.ENDDOWNRIGHT)
            and {b.GetBeginAtomIdx(), b.GetEndAtomIdx()}.intersection((root, partner))
        ):
            return False
        if direction != Chem.BondDir.NONE:
            begin, end = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
            endpoint = begin if begin in slopes else end
            up = (direction == Chem.BondDir.ENDUPRIGHT) == (endpoint == begin)
            carrier = end if endpoint == begin else begin
            slopes[endpoint][carrier] = up
    if any(len(s) != len(set(s.values())) for s in slopes.values()):
        return False
    stereo = axis.GetStereo()
    if stereo in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS,
                  Chem.BondStereo.STEREOE, Chem.BondStereo.STEREOZ) and all(slopes.values()):
        carriers = tuple(axis.GetStereoAtoms())
        if len(carriers) != 2:
            return False
        sides = []
        for endpoint, carrier in zip((root, partner), carriers, strict=True):
            marked, up = next(iter(slopes[endpoint].items()))
            sides.append(up if marked == carrier else not up)
        return (sides[0] == sides[1]) == (stereo in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOZ))
    return True


def _constraints(mol, root, partner, starts):
    """Return the pointwise fixed atoms for a supported comparison."""
    n = mol.GetNumAtoms()
    if not all(type(v) is int and 0 <= v < n for v in (root, partner, *starts)):
        return None
    if len(starts) != 2 or len({root, partner, *starts}) != 4:
        return None
    if len(Chem.GetMolFrags(mol)) != 1 or any(
        g.GetGroupType() != Chem.StereoGroupType.STEREO_ABSOLUTE
        for g in mol.GetStereoGroups()
    ):
        return None
    axis = mol.GetBondBetweenAtoms(root, partner)
    if axis is None or axis.GetBondType() != Chem.BondType.DOUBLE or axis.IsInRing():
        return None
    if axis.GetStereo() not in (
        Chem.BondStereo.STEREONONE,
        Chem.BondStereo.STEREOANY,
        Chem.BondStereo.STEREOCIS,
        Chem.BondStereo.STEREOTRANS,
        Chem.BondStereo.STEREOE,
        Chem.BondStereo.STEREOZ,
    ):
        return None
    if not supported_axis_drawing(mol, axis):
        return None
    ns = [tuple(w.GetIdx() for w in a.GetNeighbors()) for a in mol.GetAtoms()]
    if set(ns[root]) != {partner, *starts}:
        return None

    fixed = {root, partner}
    queue = [partner]
    for v in queue:
        for w in ns[v]:
            if w not in fixed:
                queue.append(w)
                fixed.add(w)

    for a in mol.GetAtoms():
        v, z, tag = a.GetIdx(), a.GetAtomicNum(), a.GetChiralTag()
        if (
            a.HasQuery()
            or a.GetIsAromatic()
            or a.GetFormalCharge()
            or a.GetNumRadicalElectrons()
            or a.GetTotalNumHs()
        ):
            return None
        if v in (root, partner):
            if z != 6 or len(ns[v]) != 3 or tag != _UNSET:
                return None
            continue
        if len(ns[v]) != _DEGREE.get(z):
            return None
        if tag != _UNSET:
            if z != 6 or tag not in (_CW, _CCW):
                return None
        elif z == 7:
            # Admit ordinary unconfigured acyclic trialkylamines only.
            if a.IsInRing() or any(
                w.GetAtomicNum() != 6 or w.GetDegree() != 4 for w in a.GetNeighbors()
            ):
                return None
        elif z == 6:
            # Two identical terminal atoms can be transposed independently of
            # every other atom and tag. Any remaining unconfigured carbon
            # must retain its entire frame for every possible completion.
            leaves = [
                (w.GetAtomicNum(), w.GetIsotope())
                for w in a.GetNeighbors()
                if w.GetDegree() == 1
            ]
            if len(leaves) == len(set(leaves)):
                fixed.add(v)
                fixed.update(ns[v])
    return None if fixed.intersection(starts) else fixed


def _verify(mol, starts, fixed, image):
    n = mol.GetNumAtoms()
    if (
        not isinstance(image, Sequence)
        or len(image) != n
        or any(type(v) is not int for v in image)
        or set(image) != set(range(n))
        or any(image[v] != v for v in fixed)
    ):
        return False
    left, right = starts
    if image[left] != right or image[right] != left:
        return False
    for a in mol.GetAtoms():
        b = mol.GetAtomWithIdx(image[a.GetIdx()])
        if (a.GetAtomicNum(), a.GetIsotope()) != (b.GetAtomicNum(), b.GetIsotope()):
            return False
        src, dst = a.GetChiralTag(), b.GetChiralTag()
        if (src == _UNSET) != (dst == _UNSET):
            return False
        if src != _UNSET:
            order = [w.GetIdx() for w in b.GetNeighbors()]
            mapped = [image[w.GetIdx()] for w in a.GetNeighbors()]
            if set(mapped) != set(order):
                return False
            slots = [order.index(w) for w in mapped]
            odd = sum(i > j for i, j in combinations(slots, 2)) % 2
            if odd != (src != dst):
                return False
    for bond in mol.GetBonds():
        other = mol.GetBondBetweenAtoms(
            image[bond.GetBeginAtomIdx()], image[bond.GetEndAtomIdx()]
        )
        if other is None or bond.GetBondType() != other.GetBondType():
            return False
    return True


def verify_signed_arm_exchange(mol, root, partner, starts, image):
    """Independently replay a permutation using bond incidences and local frames."""
    fixed = _constraints(mol, root, partner, starts)
    return fixed is not None and _verify(mol, starts, fixed, image)


def find_signed_arm_exchange(mol, root, partner, starts):
    """Return a checked atom permutation, or None when no witness was established.

    The scope is a bridge C=C as the sole multiple bond, neutral ordinary
    valences, and carbon tetrahedral tags. Trigonal B and acyclic trialkyl N
    are admitted. The two arms can meet again anywhere on the root side.
    An untagged carbon with no identical terminal pair must be pointwise fixed
    with its neighbors, so every completion of its configuration is preserved.
    """
    fixed = _constraints(mol, root, partner, starts)
    if fixed is None:
        return None
    # The target C=C geometry supplies no auxiliary information in this
    # comparison. Preserve all tetrahedral tags on the matching copies.
    query = Chem.Mol(mol)
    query.GetBondBetweenAtoms(root, partner).SetStereo(Chem.BondStereo.STEREONONE)
    for bond in query.GetBonds():
        bond.SetBondDir(Chem.BondDir.NONE)
    left, right = starts
    for atom in query.GetAtoms():
        v = atom.GetIdx()
        atom.SetAtomMapNum(v + 1 if v in fixed or v in starts else 0)
    target = Chem.Mol(query)
    target.GetAtomWithIdx(right).SetAtomMapNum(left + 1)
    target.GetAtomWithIdx(left).SetAtomMapNum(right + 1)
    # A full explicit-H substructure search can enumerate exponentially many
    # equivalent hydrogen matches. Use canonical atom numbers only to propose
    # a bijection, and replay it on the original, unmodified input.
    source_ranks = Chem.CanonicalRankAtoms(query, breakTies=True)
    target_ranks = Chem.CanonicalRankAtoms(target, breakTies=True)
    by_rank = {rank: v for v, rank in enumerate(target_ranks)}
    image = tuple(by_rank[rank] for rank in source_ranks)
    return image if _verify(mol, starts, fixed, image) else None
