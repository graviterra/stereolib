"""Ligand priority on neutral localized graphs, including donor comparisons on carbon rings.

Each occurrence remembers the ordered path inside its current biconnected block.
Auxiliary stereochemistry can require the complete retained tree at a focus.
"""

import argparse
import json
from dataclasses import asdict, dataclass
from itertools import combinations

from alkene_occurrence_priority import reporters, retained_observations
from exocyclic_ring_priority import compare_retained_ring_donors
from mixed_ring_priority import ring_donor_comparison
from monocyclic_alkene_priority import DOUBLE, SINGLE, ST, VALENCE
from rdkit import Chem

# Isotope.java at Centres aaed608. Key zero is the natural-composition weight.
# Rule2.java uses the integer mass number for explicit isotopes absent here.
_WEIGHTS = {
    1: {0: 1.007941, 1: 1.007825, 2: 2.014102},
    6: {0: 12.010736, 12: 12.000000, 13: 13.003355},
    7: {0: 14.006703, 14: 14.003074, 15: 15.000109},
    8: {0: 15.999405, 16: 15.994915, 17: 16.999132, 18: 17.999161},
    9: {0: 18.998403, 19: 18.998403},
    16: {0: 32.066085, 32: 31.972071, 33: 32.971459, 34: 33.967867, 36: 35.967081},
    17: {0: 35.452938, 35: 34.968853, 37: 36.965903},
    35: {0: 79.903528, 79: 78.918337, 81: 80.916291},
    53: {0: 126.904473, 127: 126.904473},
}


def _isotope_offsets(mol):
    # Stage 2 refines matched Rule 1 trees: each comparison of two mass
    # entries is between equal elements. Subtract their common natural
    # weight so every unmarked atom and every duplicate can share zero.
    offsets = []
    for atom in mol.GetAtoms():
        table = _WEIGHTS[atom.GetAtomicNum()]
        number = atom.GetIsotope()
        offsets.append(table.get(number, number) - table[0])
    return offsets


def _blocks(adj):
    """Partition undirected edges into vertex-biconnected blocks, including bridges."""
    n = len(adj)
    order = [-1] * n
    parent = [-1] * n
    low = [0] * n
    clock = 0
    order[0] = low[0] = 0
    todo = [(0, iter(adj[0]))]
    pending = []
    block = {}
    count = 0
    while todo:
        v, it = todo[-1]
        w = next(it, None)
        if w is not None:
            if w == parent[v]:
                continue
            if order[w] < 0:
                pending.append((v, w))
                parent[w] = v
                clock += 1
                order[w] = low[w] = clock
                todo.append((w, iter(adj[w])))
            elif order[w] < order[v]:
                pending.append((v, w))
                low[v] = min(low[v], order[w])
        else:
            todo.pop()
            u = parent[v]
            if u < 0:
                continue
            low[u] = min(low[u], low[v])
            if low[v] >= order[u]:
                while True:
                    a, b = pending.pop()
                    block[a, b] = block[b, a] = count
                    if (a, b) == (u, v):
                        break
                count += 1
    return block


def _graph(mol):
    if mol is None or not mol.GetNumAtoms() or len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("Expected one connected molecule")
    m = Chem.Mol(mol)
    if any(
        a.HasQuery()
        or a.GetIsAromatic()
        or a.GetAtomicNum() not in VALENCE
        or a.GetFormalCharge()
        or a.GetNumRadicalElectrons()
        for a in m.GetAtoms()
    ):
        raise ValueError("Unsupported element, charge, aromatic atom or radical")
    if any(
        b.HasQuery()
        or b.GetIsAromatic()
        or b.GetBondType() not in (SINGLE, DOUBLE, Chem.BondType.TRIPLE)
        for b in m.GetBonds()
    ):
        raise ValueError("Unsupported bond type")
    if any(
        g.GetGroupType() != Chem.StereoGroupType.STEREO_ABSOLUTE
        for g in m.GetStereoGroups()
    ):
        raise ValueError("Relative and disjunctive stereo are unsupported")
    Chem.SanitizeMol(m)
    if any(a.GetIsAromatic() or a.GetNumRadicalElectrons() for a in m.GetAtoms()):
        raise ValueError("Unsupported aromatic atom or radical")
    m = Chem.AddHs(m)
    z = [a.GetAtomicNum() for a in m.GetAtoms()]
    adj = [tuple(w.GetIdx() for w in a.GetNeighbors()) for a in m.GetAtoms()]
    extra = {}
    for bond in m.GetBonds():
        u, v = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        if bond.GetBondType() != SINGLE:
            extra[u, v] = extra[v, u] = int(bond.GetBondTypeAsDouble()) - 1
    if any(
        sum(1 + extra.get((i, w), 0) for w in ns) != VALENCE[z[i]]
        for i, ns in enumerate(adj)
    ):
        raise ValueError("Unsupported fixed neutral valence")
    return m, z, adj, extra


class StateLimitError(ValueError):
    """The requested expansion was not completed within the explicit state budget."""


def _dag(z, adj, block, extra, root, starts, limit):
    """Constitutional projection used by the Rule 1 comparison replays."""
    return _state_graph(z, adj, block, extra, root, starts, limit, None)[:-1]


def _state_graph(
    z, adj, block, extra, root, starts, limit, offsets, *, sites=None, observations=None
):
    # A real state's key is (prefix ID, last physical atom). A negative prefix
    # ~v starts a new local path at v. Terminal states use a negative atom
    # field and store closure span in the first field. No path tuple is copied.
    ids = {}
    keys = []

    def intern(key):
        if key not in ids:
            if len(ids) >= limit:
                raise StateLimitError(
                    "Distinct occurrence states exceed the per-endpoint budget"
                )
            ids[key] = len(keys)
            keys.append(key)
        return ids[key]

    def entering(u, v):
        if VALENCE[z[v]] == 1 and (offsets is None or not offsets[v]):
            return (0, -z[v])
        return (~u, v)

    def closure_span(q, w):
        d = 1
        while q >= 0:
            q, atom = keys[q]
            if atom == w:
                return d
            d += 1
        return d if ~q == w else 0

    tops = tuple(intern(entering(root, i)) for i in starts)
    labels = []
    marks = []
    masses = []
    edges = []
    for q, (prefix, v) in enumerate(keys):
        if observations is not None:
            observations.append(0)
        masses.append(offsets[v] if offsets is not None and v >= 0 else 0)
        if v < 0:
            labels.append(-v)
            marks.append(prefix)
            edges.append(())
            continue
        p = ~prefix if prefix < 0 else keys[prefix][1]
        labels.append(z[v])
        marks.append(0)
        children = []
        for w in adj[v]:
            copies = extra.get((v, w), 0)
            if copies:
                children.extend([intern((0, -z[w]))] * copies)
            if w == p:
                continue
            if block[p, v] != block[v, w]:
                key = entering(v, w)
            elif span := closure_span(q, w):
                key = (span, -z[w])
            elif VALENCE[z[w]] == 1:
                key = entering(v, w)
            else:
                key = (q, w)
            if sites and (v, w) in sites and key[1] >= 0:
                # A reporter belongs only to the nearer end of a real-to-real
                # double edge. Closing onto a visited carbon has no reporter.
                observations[q] = sites[v, w].fixed
            children.append(intern(key))
        edges.append(tuple(children))
    # Count unfolded paths with multiplicity. Cyclic state dependencies would
    # indicate a bug in forgetting, and may never be treated as a ranking tie.
    back = [[] for _ in keys]
    need = list(map(len, edges))
    for q, ns in enumerate(edges):
        for u in ns:
            back[u].append(q)
    queue = [q for q, d in enumerate(need) if not d]
    size = [1] * len(keys)
    height = [0] * len(keys)
    for u in queue:
        for q in back[u]:
            size[q] += size[u]
            height[q] = max(height[q], 1 + height[u])
            need[q] -= 1
            if not need[q]:
                queue.append(q)
    if len(queue) != len(keys):
        raise RuntimeError("Occurrence state graph contains a directed cycle")
    return (
        labels,
        marks,
        edges,
        tops,
        sum(size[i] for i in tops),
        max(height[i] for i in tops),
        masses,
    )


def _rank(values):
    table = {v: i for i, v in enumerate(sorted(set(values)))}
    return [table[v] for v in values]


def _compare(labels, marks, edges, tops, height, masses=None, observations=None):
    # A zero state pads all outgoing rows to width three. Its label and mark are zero.
    n = len(edges)
    arity = 3
    kids = [g + (n,) * (arity - len(g)) for g in edges] + [(n,) * arity]
    z = labels + [0]
    mark = marks + [0]
    a, b = tops if tops is not None else (0, 0)

    def stage(initial, prior_order=None, shallow_order=None):
        last = full = _rank(initial)
        if full[a] != full[b]:
            return full, (1 if full[a] > full[b] else -1, 1)
        for j in range(1, height + 1):
            if prior_order is None:
                blocks = [
                    tuple(
                        last[i] for i in sorted(g, key=full.__getitem__, reverse=True)
                    )
                    for g in kids
                ]
            else:
                order = list(zip(prior_order, full))
                deep = [
                    tuple(sorted(g, key=order.__getitem__, reverse=True)) for g in kids
                ]
                if j == 1:
                    blocks = [
                        tuple(
                            last[i]
                            for i in sorted(
                                g, key=shallow_order.__getitem__, reverse=True
                            )
                        )
                        + tuple(last[i] for i in dg)
                        for g, dg in zip(kids, deep, strict=True)
                    ]
                else:
                    blocks = [tuple(last[i] for i in dg) for dg in deep]
            last = _rank(blocks)
            full = _rank(list(zip(full, last)))
            if full[a] != full[b]:
                return full, (1 if full[a] > full[b] else -1, j + 1)
        return full, None

    atoms, choice = stage(z)
    if choice:
        return "1a", *choice
    shallow = list(zip(z, mark))
    origins, choice = stage(mark, atoms, shallow)
    if choice:
        return "Centres-1b", *choice
    prior = list(zip(atoms, origins))
    if masses is not None and any(masses):
        mass = masses + [0]
        shallow = list(zip(shallow, mass))
        isotope, choice = stage(mass, prior, shallow)
        if choice:
            return "Centres-2", *choice
        prior = list(zip(prior, isotope))
    if tops is None:
        return _rank(prior)[:-1]
    if observations is not None and any(observations):
        values = [0 if x is None else x for x in observations] + [0]
        _, choice = stage(values, prior, list(zip(shallow, values)))
        if choice and _known_through(edges, tops, observations, choice[1]):
            return "Centres-3", *choice
    return None, 0, None


def _known_through(edges, tops, observations, sphere):
    """An unknown at a later sphere cannot change an earlier Rule 3 row."""
    if None not in observations:
        return True
    frontier = set(tops)
    visited = set()
    for _ in range(sphere):
        if any(observations[i] is None for i in frontier):
            return False
        visited.update(frontier)
        frontier = {j for i in frontier for j in edges[i] if j not in visited}
    return True


class _Focus:
    """Use the compressed arms first and retain inward branches only on demand."""

    def __init__(self, z, adj, blocks, extra, root, starts, limit, offsets, sites):
        self.observations = []
        (
            self.labels,
            self.marks,
            self.edges,
            self.tops,
            self.size,
            self.height,
            self.masses,
        ) = _state_graph(
            z,
            adj,
            blocks,
            extra,
            root,
            starts,
            limit,
            offsets,
            sites=sites,
            observations=self.observations,
        )
        self.starts = starts
        self.retained = None
        self.retained_args = (
            root,
            z,
            adj,
            extra,
            offsets,
            sites,
            limit,
            StateLimitError,
            _compare,
        )
        self.contextual = bool(sites) and any(
            s.fixed is None and s.carriers is not None for s in sites.values()
        )

    def compare(self, i, j):
        tops = self.tops[i], self.tops[j]
        result = _compare(
            self.labels,
            self.marks,
            self.edges,
            tops,
            self.height,
            self.masses,
            self.observations,
        )
        if result[1] or not self.contextual or None not in self.observations:
            return result
        if self.retained is None:
            self.retained = retained_observations(*self.retained_args)
        labels, marks, edges, roots, height, masses, obs, _ = self.retained
        return _compare(
            labels,
            marks,
            edges,
            (roots[self.starts[i]], roots[self.starts[j]]),
            height,
            masses,
            obs,
        )

    @property
    def retained_size(self):
        return self.retained[-1] if self.retained is not None else 0


@dataclass(frozen=True)
class End:
    atom: int
    ligands: tuple[int, int]
    senior: int | None
    rule: str | None
    sphere: int | None
    states: int
    unfolded_occurrences: int
    retained_occurrences: int = 0


@dataclass(frozen=True)
class Reading:
    ends: tuple[End, End]
    descriptor: str | None


def read(mol, max_states=100_000, *, bond_index=None):
    """Rank the two arms at each endpoint and interpret the supplied carrier geometry.

    Rule 2 reads isotope masses after the complete Rule 1 comparison ties.
    Rule 3 uses retained reference orders from constitutional and resolved deeper
    alkene comparisons. Unknowns through the deciding sphere withhold the label.
    Matched exocyclic ring arms can decide by Rule 4b or Rule 5. Exactly one
    Rule 5 end gives seqCis/seqTrans. A None descriptor can indicate missing
    geometry or unresolved priority.
    All physical IDs follow RDKit after explicit H expansion.
    """
    if type(max_states) is not int or max_states < 1:
        raise ValueError("Expected a positive per-endpoint state budget")
    m, z, adj, extra = _graph(mol)
    eligible = [
        b
        for b in m.GetBonds()
        if b.GetBondType() == DOUBLE
        and all(
            z[i] == 6 and len(adj[i]) == 3
            for i in (b.GetBeginAtomIdx(), b.GetEndAtomIdx())
        )
    ]
    if bond_index is not None:
        if type(bond_index) is not int:
            raise ValueError("Expected an integer bond index")
        eligible = [b for b in eligible if b.GetIdx() == bond_index]
    if len(eligible) != 1:
        raise ValueError(
            "Choose one noncumulative carbon double bond by its input bond index"
        )
    bond = eligible[0]
    axis = (bond.GetBeginAtomIdx(), bond.GetEndAtomIdx())
    blocks = _blocks(adj)
    offsets = _isotope_offsets(m)
    sites = reporters(m, z, adj, bond.GetIdx(), protected=axis)
    ends = []
    for k, v in enumerate(axis):
        starts = tuple(i for i in adj[v] if i != axis[1 - k])
        focus = _Focus(z, adj, blocks, extra, v, starts, max_states, offsets, sites)
        rule, sign, sphere = focus.compare(0, 1)
        retained = focus.retained_size
        if not sign:
            rule, sign, sphere, donor_size = compare_retained_ring_donors(
                m, z, adj, extra, offsets, v, axis[1 - k], starts,
                sites, max_states, StateLimitError, _compare
            )
            retained = max(retained, donor_size)
        ends.append(
            End(
                v,
                starts,
                starts[0] if sign > 0 else starts[1] if sign < 0 else None,
                rule,
                sphere,
                len(focus.edges),
                focus.size,
                retained,
            )
        )
    desc = None
    stereo = bond.GetStereo()
    if stereo in (ST.STEREOCIS, ST.STEREOTRANS, ST.STEREOE, ST.STEREOZ):
        carriers = tuple(bond.GetStereoAtoms())
        if len(carriers) != 2 or any(
            c not in e.ligands for c, e in zip(carriers, ends, strict=True)
        ):
            raise ValueError("Bad double-bond geometry carrier")
        if all(e.senior is not None for e in ends):
            same = stereo in (ST.STEREOCIS, ST.STEREOZ)
            desc = (
                "Z"
                if same
                ^ (carriers[0] != ends[0].senior)
                ^ (carriers[1] != ends[1].senior)
                else "E"
            )
            if (ends[0].rule == "5") != (ends[1].rule == "5"):
                desc = "seqCis" if desc == "Z" else "seqTrans"
    elif stereo not in (ST.STEREONONE, ST.STEREOANY):
        raise ValueError("Unsupported double-bond stereochemistry")
    return Reading(tuple(ends), desc)


@dataclass(frozen=True)
class TetrahedralReading:
    atom: int
    frame: tuple[int, ...]
    priority: tuple[int, ...] | None
    descriptor: str | None
    states: int
    unfolded_occurrences: int
    retained_occurrences: int = 0
    ring_rule: str | None = None
    ring_sphere: int | None = None


def read_tetrahedral(mol, atom, max_states=100_000):
    """Rank four ligands, including auxiliary alkene and supported ring-donor comparisons.

    An untagged carbon with four strict priorities returns its ordering without
    a focus descriptor. Ring donors can decide by Rule 4b or Rule 5. A saturated
    carbon ring bearing flat ordinary forks can use Rule 4b with
    distinct, constitutionally achiral alkyl or haloalkyl focus branches or
    terminal H/halogens. An H/F focus with adjacent CH(CH(F)Cl) sites reports
    a certified reflection tie as ring_rule="tie", priority=None.
    """
    if type(atom) is not int or mol is None or not 0 <= atom < mol.GetNumAtoms():
        raise ValueError("Expected an input atom index")
    if type(max_states) is not int or max_states < 1:
        raise ValueError("Expected a positive state budget")
    m, z, adj, extra = _graph(mol)
    if z[atom] != 6 or len(adj[atom]) != 4:
        raise ValueError("Expected a tetrahedral carbon")
    tag = m.GetAtomWithIdx(atom).GetChiralTag()
    cw, ccw = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW
    if tag not in (cw, ccw, Chem.ChiralType.CHI_UNSPECIFIED):
        raise ValueError("Unsupported tetrahedral tag")
    starts = adj[atom]
    sites = reporters(m, z, adj, protected=(atom,))
    offsets = _isotope_offsets(m)
    focus = _Focus(
        z,
        adj,
        _blocks(adj),
        extra,
        atom,
        starts,
        max_states,
        offsets,
        sites,
    )
    score = [0] * 4
    ring_ligands = {w for w in starts if m.GetBondBetweenAtoms(atom, w).IsInRing()}
    ring_rule = ring_sphere = None
    donor_size = 0
    for i, j in combinations(range(4), 2):
        rule, sign, sphere = focus.compare(i, j)
        if {starts[i], starts[j]} == ring_ligands:
            if not sign:
                rule, sign, sphere = ring_donor_comparison(
                    m, z, adj, atom, starts[i], starts[j], sites
                )
                if not sign:
                    rule, sign, sphere, donor_size = compare_retained_ring_donors(
                        m, z, adj, extra, offsets, atom, None, (starts[i], starts[j]),
                        sites, max_states, StateLimitError, _compare,
                    )
            ring_rule, ring_sphere = rule, sphere
        if not sign:
            return TetrahedralReading(
                atom,
                starts,
                None,
                None,
                len(focus.edges),
                focus.size,
                max(focus.retained_size, donor_size),
                ring_rule if ring_rule == "tie" else None,
            )
        score[i if sign > 0 else j] += 1
    if sorted(score) != [0, 1, 2, 3]:
        raise RuntimeError("Inconsistent ligand orders")
    order = sorted(range(4), key=score.__getitem__, reverse=True)
    odd = sum(x > y for x, y in combinations(order, 2)) % 2
    desc = None if tag not in (cw, ccw) else ("R" if (tag == cw) ^ bool(odd) else "S")
    if desc and ring_rule == "5":
        desc = desc.lower()
    return TetrahedralReading(
        atom,
        starts,
        tuple(starts[i] for i in order),
        desc,
        len(focus.edges),
        focus.size,
        max(focus.retained_size, donor_size),
        ring_rule,
        ring_sphere,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("smiles")
    p.add_argument("--max-states", type=int, default=100_000)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--bond", type=int, help="index of the target carbon double bond")
    mode.add_argument("--atom", type=int, help="index of a tetrahedral carbon")
    args = p.parse_args()
    try:
        m = Chem.MolFromSmiles(args.smiles)
        result = (
            read(m, args.max_states, bond_index=args.bond)
            if args.atom is None
            else read_tetrahedral(m, args.atom, args.max_states)
        )
    except ValueError as exc:
        p.error(str(exc))
    print(json.dumps(asdict(result), indent=2))
