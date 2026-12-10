"""Compare two constitutionally identical stereogenic pendants at a ring carbon."""

from dataclasses import dataclass
from itertools import combinations

from branched_cycloalkane_stereo import _letter
from rdkit import Chem
from unicyclic_constitutional_priority import _arm_key, _combine, _graph


@dataclass(frozen=True)
class SideChainAssignment:
    descriptor: str | None
    rule: str
    distance: int | None
    chains: tuple[tuple[tuple[int, str], ...], tuple[tuple[int, str], ...]]
    first_wins: bool | None


def _child(atom, parent):
    return [n.GetIdx() for n in atom.GetNeighbors() if n.GetIdx() != parent]


def _chain(m, root, entry, inward):
    # The inward branch belongs to the ORIGINAL focus digraph. It already
    # contains both ring paths, with duplicate leaves where they return to root.
    todo = [(entry, root, 1)]
    nodes = []
    keys = {}
    while todo:
        v, p, depth = todo.pop()
        a = m.GetAtomWithIdx(v)
        kids = _child(a, p)
        nodes.append((v, p, depth, kids))
        todo.extend((k, v, depth + 1) for k in kids)
    for v, _, _, kids in reversed(nodes):
        keys[v] = _combine(m.GetAtomWithIdx(v).GetAtomicNum(), [keys[k] for k in kids])
    back = {entry: inward}
    sequence = {}
    for v, p, depth, kids in nodes:
        a = m.GetAtomWithIdx(v)
        if not kids:
            continue
        ranks = {k: keys[k] for k in kids}
        ranks[p] = back.pop(v)
        # At this site strictly ordered carbon ligands give uppercase auxiliaries.
        # A repeated outward branch is accepted only when it has intrinsically
        # identical terminal atoms. This excludes hidden stereo-dependent sites.
        tag = a.GetChiralTag()
        if len(set(ranks.values())) == 4:
            if tag not in (
                Chem.ChiralType.CHI_TETRAHEDRAL_CW,
                Chem.ChiralType.CHI_TETRAHEDRAL_CCW,
            ):
                raise ValueError("missing side-chain tetrahedral geometry")
            if depth in sequence:
                raise ValueError("multiple stereogenic occurrences at one depth")
            sequence[depth] = _letter(
                tuple(ranks[n.GetIdx()] for n in a.GetNeighbors()),
                tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW,
            )
        elif tag != Chem.ChiralType.CHI_UNSPECIFIED or not any(
            keys[k] == keys[l] and len(keys[k]) == 1 for k, l in combinations(kids, 2)
        ):
            raise ValueError("unsupported non-strict side-chain centre")
        for k in kids:
            if m.GetAtomWithIdx(k).GetAtomicNum() == 6:
                back[k] = _combine(6, [r for j, r in ranks.items() if j != k])
    return tuple(sorted(sequence.items()))


def assign_side_chain_focus(mol, root):
    """Return the single focus assignment. Chain order follows input neighbor order."""
    m = _graph(mol, root)
    cw, ccw = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW
    if (
        any(
            g.GetGroupType() != Chem.StereoGroupType.STEREO_ABSOLUTE
            for g in m.GetStereoGroups()
        )
        or any(
            a.GetChiralTag() not in (cw, ccw, Chem.ChiralType.CHI_UNSPECIFIED)
            for a in m.GetAtoms()
        )
        or any(b.GetStereo() != Chem.BondStereo.STEREONONE for b in m.GetBonds())
    ):
        raise ValueError("expected absolute tetrahedral geometry")
    ring = set(m.GetRingInfo().AtomRings()[0])
    atom = m.GetAtomWithIdx(root)
    frame = [a.GetIdx() for a in atom.GetNeighbors()]
    ends = [v for v in frame if v not in ring]
    ranks = {v: _arm_key(m, root, v) for v in frame}
    u, v = ends
    if (
        m.GetAtomWithIdx(u).GetAtomicNum() != 6
        or ranks[u] != ranks[v]
        or len(set(ranks.values())) != 3
    ):
        raise ValueError(
            "expected two equal carbon pendants and two distinct ring arms"
        )
    chains = tuple(
        _chain(m, root, e, _combine(6, [r for k, r in ranks.items() if k != e]))
        for e in ends
    )
    left, right = chains
    if [d for d, _ in left] != [d for d, _ in right]:
        raise ValueError("side-chain auxiliary positions differ")
    if left == right:
        return SideChainAssignment(None, "tie", None, chains, None)
    ref, other = left[0][1], right[0][1]
    for (depth, x), (_, y) in zip(left[1:], right[1:], strict=True):
        if (x == ref) != (y == other):
            first, rule = x == ref, "4b"
            break
    else:
        first, rule, depth = ref == "R", "5", left[0][0]
    if atom.GetChiralTag() not in (cw, ccw):
        raise ValueError("the resolved focus requires specified tetrahedral geometry")
    win = u if first else v
    descriptor = _letter(
        tuple((ranks[k], k == win) for k in frame), atom.GetChiralTag() == cw
    )
    return SideChainAssignment(
        descriptor.lower() if rule == "5" else descriptor, rule, depth, chains, first
    )
