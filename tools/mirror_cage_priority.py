"""Certify a Rule 5 tetrahedral priority from a mirror and two entry auxiliaries.

Domain: a connected carbon cage with three single carbon bonds and one
explicit hydrogen per carbon, assigned tetrahedral frames, and carbon sites
either unspecified or 13C. The local test needs exactly one constitutionally
and isotopically tied pair at the focus. A frame-reversing automorphism
exchanging that pair identifies its arms through Rule 4c: ordinary descriptors
on corresponding occurrences invert, like/unlike pairs are preserved, and
lowercase descriptors are mirror invariant. At the entry of each arm, redirect
the original occurrence tree to the neighbour and rank all four directions
through Rule 2. Opposite strict R/S auxiliary descriptors then decide the
main pair by Rule 5 at its first entry. No later auxiliary can override it.
Return None when the sufficient hypotheses fail; a resource limit raises.
"""
from dataclasses import dataclass
from itertools import combinations, groupby

from rdkit import Chem

from alkene_occurrence_priority import retained_tree
from alkene_rule1a_reporter import ReporterLimit
from isotope_priority_key import priority_keys


CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def _permutation_odd(before, after):
    return sum(before.index(a) > before.index(b) for a, b in combinations(after, 2)) % 2


@dataclass(frozen=True)
class EntryAuxiliary:
    atom: int
    order: tuple[int, ...]
    hand: str


@dataclass(frozen=True)
class MirrorDecision:
    root: int
    mirror: tuple[int, ...]
    entries: tuple[EntryAuxiliary, EntryAuxiliary]
    order: tuple[int, ...]
    descriptor: str


def mirror_cage_priority(mol, root, *, max_nodes=100_000, max_rows=5_000_000,
                         max_maps=10_000):
    """Return a certificate or None for a supported, fully framed CH cage."""
    if min(max_nodes, max_rows, max_maps) < 1:
        raise ValueError("Expected positive resource limits")
    atoms = list(mol.GetAtoms())
    z = [a.GetAtomicNum() for a in atoms]
    adj = [tuple(n.GetIdx() for n in a.GetNeighbors()) for a in atoms]
    masses = [a.GetIsotope() for a in atoms]
    frames = [a.GetChiralTag() for a in atoms]
    if type(root) is not int or not 0 <= root < len(z) or z[root] != 6:
        raise ValueError("Expected a carbon root in the input cage")
    if len(Chem.GetMolFrags(mol)) != 1 or any(
        b.HasQuery() or b.GetBondType() != Chem.BondType.SINGLE for b in mol.GetBonds()
    ):
        raise ValueError("Expected a connected single-bond cage")
    for i, atom in enumerate(atoms):
        neighbours = sorted(z[j] for j in adj[i])
        ok = ((z[i] == 6 and neighbours == [1, 6, 6, 6] and frames[i] in (CW, CCW)
               and masses[i] in (0, 13)) or
              (z[i] == 1 and neighbours == [6] and masses[i] == 0))
        if not ok or atom.HasQuery() or atom.GetFormalCharge() or atom.GetNumRadicalElectrons():
            raise ValueError("Expected configured CH sites with natural H and natural C or carbon-13")

    physical, tree, _, origins, mass, _, _ = retained_tree(
        root, z, adj, {}, masses, {}, max_nodes, ReporterLimit)

    def groups(node):
        # The parent-facing bond is directed outward too at an auxiliary root.
        # Original return depths and duplicate labels survive redirection.
        branches = [(node, w) for w in tree[node]]
        words = priority_keys(
            branches, lambda edge: ((edge[1], x) for x in tree[edge[1]] if x != edge[0]),
            lambda edge: (z[physical[edge[1]]], origins[edge[1]], mass[edge[1]]),
            max_rows=max_rows)
        ranked = sorted(zip(words, tree[node]), key=lambda item: item[0], reverse=True)
        return [tuple(v for _, v in block) for _, block in groupby(ranked, key=lambda item: item[0])]

    blocks = groups(0)
    if sorted(map(len, blocks)) != [1, 1, 2]:
        return None
    pair, = (block for block in blocks if len(block) == 2)
    a, b = (physical[v] for v in pair)
    # Matches with unspecified isotope in an RDKit query may include a labelled
    # atom; check exact isotope equality explicitly for every atom below.
    maps = mol.GetSubstructMatches(mol, uniquify=False, maxMatches=max_maps+1)
    mirror = None
    for index, p in enumerate(maps):
        if index == max_maps:
            raise ReporterLimit("Cage mirror search exceeds the map budget")
        if p[root] != root or p[a] != b or p[b] != a or any(masses[i] != masses[j] for i,j in enumerate(p)):
            continue
        if all(bool(_permutation_odd(adj[j], [p[k] for k in adj[i]])) == (frames[i] == frames[j])
               for i,j in enumerate(p) if z[i] == 6):
            mirror = p
            break
    if mirror is None:
        return None

    def hand(i, order):
        return "R" if (frames[i] == CW) != bool(_permutation_odd(adj[i], order)) else "S"

    entries = []
    for node in pair:
        parts = groups(node)
        if len(parts) != 4:
            return None
        order = tuple(physical[block[0]] for block in parts)
        i = physical[node]
        entries.append(EntryAuxiliary(i, order, hand(i, order)))
    if {e.hand for e in entries} != {"R", "S"}:
        return None
    senior, junior = sorted(entries, key=lambda e: e.hand)
    order = tuple(i for block in blocks for i in (
        (senior.atom, junior.atom) if block == pair else (physical[block[0]],)))
    return MirrorDecision(root, mirror, (senior, junior), order, hand(root, order).lower())
