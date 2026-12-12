"""Ligand priority on neutral localized graphs, including donor comparisons on carbon rings.

Each occurrence remembers the ordered path inside its current biconnected block.
Auxiliary stereochemistry can require the complete retained tree at a focus.
"""

import argparse
import json
from dataclasses import asdict, dataclass
from itertools import combinations

from alkene_occurrence_priority import reporters, retained_observations
from branched_cage_priority import CageComparison, compare_cage_trees
from core_copy_priority import compare_physical_exchange, compare_single_donors
from exocyclic_ring_priority import compare_retained_ring_donors
from mixed_ring_priority import ring_donor_comparison
from monocyclic_alkene_priority import DOUBLE, SINGLE, ST, VALENCE as MONOCYCLIC_VALENCE
from signed_arm_exchange import find_signed_arm_exchange, supported_axis_drawing
from rdkit import Chem

VALENCE = {**MONOCYCLIC_VALENCE, 5: 3}

# Isotope.java at Centres aaed608. Key zero is the natural-composition weight.
# Rule2.java uses the integer mass number for explicit isotopes absent here.
_WEIGHTS = {
    1: {0: 1.007941, 1: 1.007825, 2: 2.014102},
    5: {0: 10.811028, 10: 10.012937, 11: 11.009305},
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


def _graph(mol, *, allow_trigonal_boron=False):
    if mol is None or not mol.GetNumAtoms() or len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("Expected one connected molecule")
    m = Chem.Mol(mol)
    if any(
        a.GetAtomicNum() == 5 and a.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
        for a in m.GetAtoms()
    ):
        # Sanitization can clear a local tag on a trigonal boron.
        raise ValueError("Unsupported stereochemical tag on boron")
    if any(
        a.HasQuery()
        or a.GetIsAromatic()
        or a.GetAtomicNum() not in (VALENCE if allow_trigonal_boron else MONOCYCLIC_VALENCE)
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
    if any(
        a.GetAtomicNum() == 5
        and (a.GetDegree() != 3 or a.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED)
        for a in m.GetAtoms()
    ):
        raise ValueError("Expected untagged three-coordinate boron with single bonds")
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


def _compare(labels, marks, edges, tops, height, masses=None, observations=None, *, atomic_only=False):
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
    if atomic_only:
        return None, 0, None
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
    unfolded_occurrences: int | None
    retained_occurrences: int = 0
    physical_exchange_atoms: int = 0
    signed_exchange: tuple[int, ...] | None = None
    cage_comparison: CageComparison | None = None
    bridge_lengths: tuple[int, int] | None = None


@dataclass(frozen=True)
class Reading:
    ends: tuple[End, End]
    descriptor: str | None
    cage_profiles_cis_trans_to_cl: tuple[str, str] | None = None


def _unequal_bridge_lengths(mol, axis):
    """Trace the two carbon bridges between the hubs of a bicyclo[a.b.0] monoalkene."""
    x, y = axis
    if mol.GetNumBonds() - mol.GetNumAtoms() != 1:
        return None
    if not supported_axis_drawing(mol, mol.GetBondBetweenAtoms(x, y)):
        return None
    carbons = 0
    for atom in mol.GetAtoms():
        if atom.GetAtomicNum() not in (1, 6) or atom.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED:
            return None
        carbons += atom.GetAtomicNum() == 6
    lengths = ({}, {})
    seen = set()
    for neighbor in mol.GetAtomWithIdx(x).GetNeighbors():
        first = neighbor.GetIdx()
        if first == y:
            continue
        prev, cur, count = x, first, 0
        while cur != y:
            atom = mol.GetAtomWithIdx(cur)
            if cur == x or cur in seen or atom.GetAtomicNum() != 6:
                return None
            seen.add(cur)
            onward = [a.GetIdx() for a in atom.GetNeighbors() if a.GetIdx() != prev and a.GetAtomicNum() == 6]
            if len(onward) != 1:
                return None
            prev, cur = cur, onward[0]
            count += 1
        lengths[0][first] = lengths[1][prev] = count
    if len(seen) + 2 != carbons or len(set(lengths[0].values())) != 2:
        return None
    return lengths


def read(mol, max_states=100_000, *, bond_index=None, core_copies="consensus",
         cage_order="consensus"):
    """Rank the two arms at each endpoint and interpret the supplied carrier geometry.

    Rule 2 reads isotope masses after the complete Rule 1 comparison ties.
    Rule 3 uses retained reference orders from constitutional and resolved deeper
    alkene comparisons. Unknowns through the deciding sphere withhold the label.
    Matched exocyclic ring arms can decide by Rule 4b or Rule 5. Exactly one
    Rule 5 end gives seqCis/seqTrans. A None descriptor can indicate missing
    geometry or unresolved priority.
    For mirror-related ligands with distinct nearest Rule 1a donor sites of
    uniform hand on each ray, and for admitted flat-fork Rule 4b wins,
    core_copies selects full or suppressed focus-bond copies.
    The default consensus requires both calculations to agree.
    A verified cyclic arm exchange can also compare ordinary donor hands
    that reverse on ring closure. When their relative parity and the first
    deciding occurrence are certified, physical_exchange_atoms gives the
    explicit atom count and unfolded_occurrences is None.
    A signed_exchange gives a replayable atom permutation proving an exact tie.
    On uniform branched cage trees, cage_order selects grouped or pooled Rule
    4b readings. Consensus needs agreement on the senior arm. cage_comparison
    reports both signs in input ligand order and their separate donor spheres.
    cage_profiles_cis_trans_to_cl records the two signed ligand classes in
    physical carrier order, including a specified pairing with an unresolved CIP label.
    On unequal unsubstituted methylene bridges, bridge_lengths gives the two
    carbon counts in local ligand order. The state budget bounds the number
    of physical atoms scanned (including explicit H); states is this count per
    end, and unfolded_occurrences is None. Smaller budgets use the usual
    bounded occurrence comparison. All physical IDs follow RDKit after H expansion.
    """
    if core_copies not in ("consensus", "full", "suppressed"):
        raise ValueError("Expected consensus, full or suppressed for core_copies")
    if cage_order not in ("consensus", "grouped", "pooled"):
        raise ValueError("Expected consensus, grouped or pooled for cage_order")
    if type(max_states) is not int or max_states < 1:
        raise ValueError("Expected a positive per-endpoint state budget")
    m, z, adj, extra = _graph(mol, allow_trigonal_boron=True)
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
    has_boron = 5 in z
    bridges = _unequal_bridge_lengths(m, axis) if len(z) <= max_states and len(extra) == 2 else None
    ends = []
    for k, v in enumerate(axis):
        starts = tuple(i for i in adj[v] if i != axis[1 - k])
        if bridges is not None:
            lengths = tuple(bridges[k][i] for i in starts)
            shorter = min(lengths)
            # Sphere b+1 reaches the opposite hub on the shorter bridge.
            # In sphere b+2 its carbon continuations beat the methylene C,H,H.
            ends.append(End(v, starts, starts[lengths.index(shorter)], "1a", shorter + 2,
                            len(z), None, bridge_lengths=lengths))
            continue
        exchange = compare_physical_exchange(m, z, adj, v, axis[1 - k], starts, max_states)
        if exchange is not None:
            rule, sign, sphere = exchange
            senior = starts[0] if sign > 0 else starts[1] if sign < 0 else None
            ends.append(
                End(v, starts, senior, rule, sphere, len(z), None, physical_exchange_atoms=len(z))
            )
            continue
        # A verified exchange proves equality before auxiliary descriptors are
        # needed. Preserve the earlier physical comparators and their evidence.
        can_exchange = len(z) <= max_states and z[starts[0]] == z[starts[1]]
        if has_boron and can_exchange:
            cages = compare_cage_trees(m, z, adj, v, axis[1 - k], starts)
            if cages is not None and cages.profiles[0] != cages.profiles[1]:
                rule, sign, sphere = cages.decision(cage_order)
                senior = starts[0] if sign > 0 else starts[1] if sign < 0 else None
                ends.append(End(v, starts, senior, rule, sphere, len(z), None,
                                cage_comparison=cages))
                continue
            image = find_signed_arm_exchange(m, v, axis[1 - k], starts)
            if image is not None:
                ends.append(End(v, starts, None, "tie", None, len(z), None,
                                physical_exchange_atoms=len(z), signed_exchange=image,
                                cage_comparison=cages))
                continue
            if cages is not None:
                ends.append(End(v, starts, None, "tie", None, len(z), None,
                                cage_comparison=cages))
                continue
        focus = _Focus(z, adj, blocks, extra, v, starts, max_states, offsets, sites)
        rule, sign, sphere = focus.compare(0, 1)
        retained = focus.retained_size
        if not sign:
            result = compare_single_donors(
                m, z, adj, extra, offsets, v, axis[1 - k], starts, max_states,
                StateLimitError, _compare, core_copies,
            )
            if result is None:
                result = compare_retained_ring_donors(
                    m, z, adj, extra, offsets, v, axis[1 - k], starts,
                    sites, max_states, StateLimitError, _compare, core_mode=core_copies,
                )
            rule, sign, sphere, donor_size = result
            retained = max(retained, donor_size)
            if (not has_boron and can_exchange and rule is None and not retained
                    and m.GetRingInfo().NumRings()
                    and any(a.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
                            for a in m.GetAtoms())):
                image = find_signed_arm_exchange(m, v, axis[1 - k], starts)
                if image is not None:
                    ends.append(End(v, starts, None, "tie", None, len(focus.edges),
                                    focus.size, retained, len(z), image))
                    continue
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
    paired_profiles = None
    stereo = bond.GetStereo()
    if stereo in (ST.STEREOCIS, ST.STEREOTRANS, ST.STEREOE, ST.STEREOZ):
        carriers = tuple(bond.GetStereoAtoms())
        if len(carriers) != 2 or any(
            c not in e.ligands for c, e in zip(carriers, ends, strict=True)
        ):
            raise ValueError("Bad double-bond geometry carrier")
        same = stereo in (ST.STEREOCIS, ST.STEREOZ)
        for k, end in enumerate(ends):
            if end.cage_comparison is not None:
                index = end.ligands.index(carriers[k])
                if same != (z[carriers[1 - k]] == 17):
                    index = 1 - index
                words = end.cage_comparison.profiles
                paired_profiles = (words[index], words[1 - index])
        if all(e.senior is not None for e in ends):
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
    return Reading(tuple(ends), desc, paired_profiles)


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
    a certified reflection tie as ring_rule="tie", priority=None. Certain
    saturated flat-fork rings with distinct achiral exterior ligands also
    admit a Rule 4b comparison or an exact ring-exchange tie.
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


def read_smiles(smiles, max_states=100_000, *, bond_index=None, core_copies="consensus",
                cage_order="consensus"):
    """Read a drawn alkene, retaining explicit cage-arm pairing from SMILES slashes."""
    mol = Chem.MolFromSmiles(smiles)
    options = dict(bond_index=bond_index, core_copies=core_copies, cage_order=cage_order)
    result = read(mol, max_states, **options)
    if not any(mark in smiles for mark in ("/", "\\")):
        return result
    endpoints = tuple(e.atom for e in result.ends)
    axis = mol.GetBondBetweenAtoms(*endpoints)
    if not any(e.cage_comparison or e.bridge_lengths for e in result.ends):
        # The bounded occurrence comparison may finish below the physical
        # certificate's budget. Recognize the same drawing independently of
        # the ranking route, without allocating any new occurrence states.
        if axis.GetStereo() != ST.STEREONONE or _unequal_bridge_lengths(mol, endpoints) is None:
            return result
    # Legacy SMILES stereo cleanup can erase both carrier slashes on these
    # matched arms or on small cyclic alkenes. Recover only the selected axis geometry,
    # keeping the ordinary parser's atom numbering and local configurations.
    drawn = Chem.MolFromSmiles(smiles, sanitize=False)
    Chem.SanitizeMol(drawn)
    axes = [b for b in drawn.GetBonds() if b.GetBondType() == DOUBLE]
    if len(axes) != 1 or not supported_axis_drawing(drawn, axes[0]):
        raise ValueError("Inconsistent or unsupported bond directions on cage alkene")
    if axis.GetStereo() != ST.STEREONONE:
        return result
    Chem.SetBondStereoFromDirections(drawn)
    drawn = Chem.RemoveHs(drawn)

    def indexed_graph(m):
        atoms = [(a.GetAtomicNum(), a.GetIsotope()) for a in m.GetAtoms()]
        bonds = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx(), b.GetBondType()) for b in m.GetBonds()]
        return atoms, bonds

    if indexed_graph(mol) != indexed_graph(drawn):
        return result
    source = drawn.GetBondWithIdx(axis.GetIdx())
    if source.GetStereo() not in (ST.STEREOCIS, ST.STEREOTRANS, ST.STEREOE, ST.STEREOZ):
        return result
    axis.SetStereoAtoms(*source.GetStereoAtoms())
    axis.SetStereo(source.GetStereo())
    return read(mol, max_states, **options)


def read_pairing_smiles(smiles, max_states=100_000, *, bond_index=None):
    """Compare both formal pairings of a marked C=C with all other input frames fixed.

    Read slash directions before stereogenicity cleanup. Bond indices refer
    to the literal SMILES graph, including any separately written hydrogen.
    """
    from alkene_pairing_action import analyze_pairing

    params = Chem.SmilesParserParams()
    params.allowCXSMILES = False
    params.parseName = False
    params.sanitize = False
    params.removeHs = False
    mol = Chem.MolFromSmiles(smiles, params)
    if mol is None:
        raise ValueError("Invalid directional SMILES")
    # Analyze the literal tags. The graph admission step checks them before
    # sanitization (which can erase a tag, e.g. on trigonal boron).
    Chem.SetBondStereoFromDirections(mol)
    if bond_index is None:
        axes = [b.GetIdx() for b in mol.GetBonds() if b.GetBondType() == DOUBLE and all(
            a.GetAtomicNum() == 6 and all(other.GetIdx() == b.GetIdx() or other.GetBondType() == SINGLE
                                          for other in a.GetBonds())
            for a in (b.GetBeginAtom(), b.GetEndAtom()))]
        if len(axes) != 1:
            raise ValueError("Select one ordinary carbon double bond with --bond")
        bond_index = axes[0]
    return analyze_pairing(mol, bond_index, max_states=max_states)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("smiles")
    p.add_argument("--max-states", type=int, default=100_000)
    p.add_argument("--cage-order", choices=("consensus", "grouped", "pooled"),
                   default="consensus", help="Rule 4b branch ordering for uniform cage trees")
    p.add_argument("--pairing-orbits", action="store_true",
                   help="compare the two formal alkene pairings by signed graph symmetry")
    p.add_argument("--core-copies", choices=("consensus", "full", "suppressed"), default="consensus",
                   help="focus-bond convention for supported alkene donor comparisons")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--bond", type=int, help="index of the target carbon double bond")
    mode.add_argument("--atom", type=int, help="index of a tetrahedral carbon")
    args = p.parse_args()
    try:
        if args.atom is not None and (args.core_copies != "consensus" or args.cage_order != "consensus"):
            p.error("--core-copies and --cage-order apply to alkene comparisons")
        if args.pairing_orbits:
            if args.atom is not None or args.core_copies != "consensus" or args.cage_order != "consensus":
                p.error("--pairing-orbits compares alkene geometry independently of CIP options")
            result = read_pairing_smiles(args.smiles, args.max_states, bond_index=args.bond)
        elif args.atom is None:
            result = read_smiles(args.smiles, args.max_states, bond_index=args.bond,
                                 core_copies=args.core_copies, cage_order=args.cage_order)
        else:
            result = read_tetrahedral(Chem.MolFromSmiles(args.smiles), args.atom, args.max_states)
    except ValueError as exc:
        p.error(str(exc))
    print(json.dumps(asdict(result), indent=2))
