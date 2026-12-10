"""Compare the two Rule 4b orderings on uniform binary trees of signed boron cages."""

from dataclasses import dataclass
from itertools import combinations

from rdkit import Chem

from signed_arm_exchange import supported_axis_drawing


# Atoms 4 and 10 are the two CH(F) sites. The pattern uses the opposite
# written traversal on the second bridge. Atom 0 is the only boron with two
# neighbours inside the pattern. Its third single bond is the attachment.
_CAGE = Chem.MolFromSmarts("[B]1[CH2][B]2[CH2][CH]([F])[CH2][B]([CH2]1)[CH2][CH]([F])[CH2]2")
_UNSET = Chem.ChiralType.CHI_UNSPECIFIED
_CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
_CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


@dataclass(frozen=True)
class CageComparison:
    """Profiles use H for homogeneous rails and M for mixed rails, higher child first."""

    profiles: tuple[str, str]
    first_sphere: int
    second_sphere: int
    grouped_sign: int
    pooled_sign: int

    def decision(self, order):
        if order == "grouped" and self.grouped_sign:
            return "grouped-4b", self.grouped_sign, self.first_sphere
        if order == "pooled" and self.pooled_sign:
            return "pooled-4b", self.pooled_sign, self.second_sphere
        if order == "consensus" and self.grouped_sign == self.pooled_sign != 0:
            # The two readings have different first deciding spheres.
            return "4b", self.grouped_sign, None
        return None, 0, None


def compare_cage_trees(mol, z, adj, root, partner, starts):
    """Return both scores for admitted Cl/F-substituted alkenes on the explicit-H graph.

    The caller supplies the sanitized neutral valences from the polycyclic reader.
    Every heavy atom must belong to the axis, a checked cage, or a saturated
    linker. Missing or additional stereo, isotope edits, and nonuniform trees
    decline this comparison.
    """
    other = [w for w in adj[partner] if w != root]
    if sorted(z[w] for w in other) != [9, 17] or any(a.GetIsotope() for a in mol.GetAtoms()):
        return None
    axis = mol.GetBondBetweenAtoms(root, partner)
    if axis.IsInRing() or not supported_axis_drawing(mol, axis):
        return None

    used = {root, partner, *other}
    heavy = [tuple(w for w in ns if z[w] != 1) for ns in adj]
    leaves = {}
    donors = set()
    for atoms in mol.GetSubstructMatches(_CAGE, uniquify=True, maxMatches=len(z)):
        if used.intersection(atoms):
            return None
        used.update(atoms)
        hands = []
        for site, fluorine, toward_left, toward_right in ((4, 5, 3, 6), (10, 11, 12, 9)):
            v = atoms[site]
            tag = mol.GetAtomWithIdx(v).GetChiralTag()
            hydrogens = [w for w in adj[v] if z[w] == 1]
            if tag not in (_CW, _CCW) or len(hydrogens) != 1:
                return None
            frame = [atoms[fluorine], atoms[toward_left], atoms[toward_right], hydrogens[0]]
            slots = [adj[v].index(w) for w in frame]
            odd = sum(a > b for a, b in combinations(slots, 2)) % 2
            hands.append(bool(odd) ^ (tag == _CW))
            donors.add(v)
        entry = atoms[0]
        # All internal cage ports are saturated by the query and terminal H.
        # Verify the unique external heavy edge and the valence of each head.
        external = [(v, w) for v in atoms for w in heavy[v] if w not in atoms]
        if len(external) != 1 or external[0][0] != entry:
            return None
        leaves[entry] = (external[0][1], "H" if hands[0] == hands[1] else "M")

    if not leaves or any(
        a.GetChiralTag() != _UNSET for a in mol.GetAtoms() if a.GetIdx() not in donors
    ):
        return None

    def spacer(v, parent):
        if v in used or z[v] != 6 or len(heavy[v]) != 2 or parent not in heavy[v]:
            return None
        used.add(v)
        return next(w for w in heavy[v] if w != parent)

    def subtree(v, parent, depth=0):
        if depth > len(leaves).bit_length():
            return None
        if v in leaves:
            attachment, word = leaves[v]
            return word if attachment == parent else None
        if v in used or z[v] != 7 or len(heavy[v]) != 3 or parent not in heavy[v]:
            return None
        used.add(v)
        children = []
        for link in heavy[v]:
            if link == parent:
                continue
            child = spacer(link, v)
            if child is None:
                return None
            word = subtree(child, link, depth + 1)
            if word is None:
                return None
            children.append(word)
        a, b = children
        if len(a) != len(b):
            return None
        # 'H' < 'M' in the alphabet. Put the higher grouped child first.
        return min(a, b) + max(a, b)

    profiles = []
    for start in starts:
        if start in leaves:
            word = subtree(start, root)
        else:
            top = spacer(start, root)
            if top is None or z[top] != 7:
                return None
            word = subtree(top, start)
        if word is None:
            return None
        profiles.append(word)
    left, right = profiles
    if len(left) != len(right) or len(used) != sum(t != 1 for t in z):
        return None
    height = len(left).bit_length() - 1
    first = 5 if height == 0 else 2 * height + 6
    mixed_left, mixed_right = left.count("M"), right.count("M")
    return CageComparison(
        (left, right), first, first + 4,
        (left < right) - (left > right),
        (mixed_left > mixed_right) - (mixed_left < mixed_right),
    )
