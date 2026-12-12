"""Exact port actions of an unordered marked C=C in a signed connection table.

The two ports at each carbon are incidences in RDKit neighbor order. Their
physical atoms can overlap across ends, as in a three-membered ring. A formal
pairing matches each left port to one right port. Swapping the ends inverts
this bijection. Either end flip toggles it, so exactly one flip interchanges
the two pairings. A pairing orbit says nothing about geometric realizability.

Only normalized tetrahedral tags and ordinary alkene stereo records supply
configurations. Unassigned sites carry no orientation. Atom maps, coordinates,
redundant drawing directions and derived CIP labels are not graph colours. The
marked bond's own configuration is omitted. All other specified frames must
map with their physical orientation, including under bond-end reversal.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product

from rdkit import Chem


_CT = Chem.ChiralType
_BS = Chem.BondStereo
_DOUBLE = Chem.BondType.DOUBLE
_SINGLE = Chem.BondType.SINGLE
_UNSET = (_BS.STEREONONE, _BS.STEREOANY)
_SAME = (_BS.STEREOCIS, _BS.STEREOZ)
_OPPOSITE = (_BS.STEREOTRANS, _BS.STEREOE)
_TETRA = (_CT.CHI_TETRAHEDRAL_CW, _CT.CHI_TETRAHEDRAL_CCW)


@dataclass(frozen=True)
class PortAction:
    """Source side s maps to s XOR swap_ends, slot j to j XOR its source flip."""

    swap_ends: bool
    flip_left: bool
    flip_right: bool
    status: str
    image: tuple[int, ...] | None
    states: int

    @property
    def exchanges_pairings(self):
        return self.flip_left != self.flip_right


@dataclass(frozen=True)
class PairingResult:
    """The eight port actions in lexicographic flag order and their joint cost."""

    axis: tuple[int, int]
    ports: tuple[tuple[int, int], tuple[int, int]]
    actions: tuple[PortAction, ...]
    orbit_count: int | None
    endpoint_fixed_orbit_count: int | None
    states: int


@dataclass(frozen=True)
class _Alkene:
    ends: tuple
    ports: tuple
    references: tuple
    same: bool

    def same_for(self, pair):
        """Same-side relation between the two named carrier incidences."""
        return self.same ^ (pair[0] != self.references[0]) ^ (pair[1] != self.references[1])


def _odd(order):
    return sum(a > b for a, b in combinations(order, 2)) % 2


def _check_records(mol, focus_index):
    """Require drawing-only stereo to have been converted to connection-table tags."""
    if mol.GetStereoGroups():
        raise ValueError("Enhanced stereo groups are outside the signed-graph model")
    for atom in mol.GetAtoms():
        tag = atom.GetChiralTag()
        if tag != _CT.CHI_UNSPECIFIED and (
            tag not in _TETRA or any(b.GetBondType() != _SINGLE for b in atom.GetBonds())
        ):
            raise ValueError("Unsupported non-tetrahedral atom configuration")
    directions = Chem.BondDir
    slashes = (directions.ENDUPRIGHT, directions.ENDDOWNRIGHT)
    recorded = set()
    marked = set()
    for bond in mol.GetBonds():
        direction = bond.GetBondDir()
        stereo = bond.GetStereo()
        if stereo not in (*_UNSET, *_SAME, *_OPPOSITE):
            raise ValueError("Unsupported non-alkene bond configuration")
        if direction in slashes and bond.GetBondType() == _SINGLE:
            marked.add(bond.GetIdx())
        elif direction in (directions.BEGINWEDGE, directions.BEGINDASH):
            if bond.GetBondType() != _SINGLE or bond.GetBeginAtom().GetChiralTag() not in _TETRA:
                raise ValueError("Wedge requires a normalized tetrahedral atom tag")
        elif direction == directions.EITHERDOUBLE:
            if bond.GetBondType() != _DOUBLE or stereo not in _UNSET:
                raise ValueError("Inconsistent unknown alkene geometry")
        elif direction != directions.NONE:
            raise ValueError("Unsupported drawing-only bond direction")
        if stereo in _UNSET:
            # In a conjugated triene both carrier slashes of the middle
            # alkene can also serve its neighbors' recorded configurations.
            if (bond.GetBondType() == _DOUBLE and bond.GetIdx() != focus_index
                    and all(any(cb.GetBondDir() in slashes for cb in end.GetBonds())
                            for end in (bond.GetBeginAtom(), bond.GetEndAtom()))):
                raise ValueError("Carrier directions encode unrecorded remote alkene geometry")
            continue
        refs = tuple(bond.GetStereoAtoms())
        if bond.GetBondType() != _DOUBLE or len(refs) != 2:
            raise ValueError("Bad alkene stereo carrier record")
        sides = []
        for end, ref in zip((bond.GetBeginAtom(), bond.GetEndAtom()), refs):
            slopes = set()
            for cb in end.GetBonds():
                if cb.GetBondDir() in slashes:
                    recorded.add(cb.GetIdx())
                    at_begin = cb.GetBeginAtomIdx() == end.GetIdx()
                    outward = (cb.GetBondDir() == directions.ENDUPRIGHT) == at_begin
                    slopes.add(outward ^ (cb.GetOtherAtomIdx(end.GetIdx()) != ref))
            if len(slopes) > 1:
                raise ValueError("Conflicting directions on alkene carriers")
            if slopes:
                sides.append(slopes.pop())
        if len(sides) == 2 and ((sides[0] == sides[1]) != (stereo in _SAME)):
            raise ValueError("Directions disagree with alkene stereo record")
    if not marked <= recorded:
        raise ValueError("Carrier directions require a normalized alkene stereo record")


class _Graph:
    def __init__(self, mol, bond_index, *, keep_all_frames=False):
        # Local import allows the priority reader to call this independent oracle.
        from polycyclic_alkene_priority import _graph

        if mol is None or (not keep_all_frames and (
            type(bond_index) is not int or not 0 <= bond_index < mol.GetNumBonds()
        )):
            raise ValueError("Expected the index of a carbon double bond")
        if keep_all_frames:
            bond_index = None
        _check_records(mol, bond_index)
        m, z, neighbors, _ = _graph(mol, allow_trigonal_boron=True)
        for atom in mol.GetAtoms():
            if atom.GetChiralTag() != m.GetAtomWithIdx(atom.GetIdx()).GetChiralTag():
                raise ValueError("Normalization changed a tetrahedral atom configuration")
        for bond in mol.GetBonds():
            new = m.GetBondWithIdx(bond.GetIdx())
            if (bond.GetStereo() != new.GetStereo()
                    or tuple(bond.GetStereoAtoms()) != tuple(new.GetStereoAtoms())):
                raise ValueError("Normalization changed a bond stereo record")
        self.tags = tuple(a.GetChiralTag() for a in m.GetAtoms())
        self.labels = tuple(
            (a.GetAtomicNum(), a.GetIsotope(), a.GetChiralTag() != _CT.CHI_UNSPECIFIED)
            for a in m.GetAtoms()
        )
        self.tetra = {}
        for i, tag in enumerate(self.tags):
            if tag != _CT.CHI_UNSPECIFIED:
                if len(neighbors[i]) not in (3, 4):
                    raise ValueError("Expected three or four neighbors in a tetrahedral frame")
                # For degree three the unrepresented fourth slot stays fixed.
                self.tetra[i] = neighbors[i]
        self.bonds = {}
        self.alkenes = {}
        protected = set(self.tetra)
        for b in m.GetBonds():
            ends = (b.GetBeginAtomIdx(), b.GetEndAtomIdx())
            u, v = ends
            stereo = b.GetStereo()
            focus = b.GetIdx() == bond_index
            specified = stereo not in _UNSET
            self.bonds[u, v] = self.bonds[v, u] = (int(b.GetBondType()), specified and not focus)
            if not focus and stereo == _BS.STEREONONE and b.GetBondDir() != Chem.BondDir.EITHERDOUBLE:
                continue
            ports = tuple(tuple(w for w in neighbors[i] if w != j) for i, j in (ends, ends[::-1]))
            if (b.GetBondType() != _DOUBLE or z[u] != 6 or z[v] != 6
                    or any(len(pair) != 2 for pair in ports)
                    or any(m.GetBondBetweenAtoms(i, w).GetBondType() != _SINGLE
                           for i, pair in zip(ends, ports) for w in pair)):
                raise ValueError("Expected an ordinary carbon double bond with two ports at each end")
            if specified:
                refs = tuple(b.GetStereoAtoms())
                if len(refs) != 2 or any(w not in pair for w, pair in zip(refs, ports)):
                    raise ValueError("Bad alkene stereo carrier record")
                if not focus:
                    self.alkenes[u, v] = self.alkenes[v, u] = _Alkene(ends, ports, refs, stereo in _SAME)
            if focus or specified:
                protected.update(ends)
            if focus:
                self.axis, self.ports = ends, ports
        # Identical H leaves of a nonspecial parent can be permuted freely.
        # Keep all H at marked or signed frames; elsewhere remove only groups
        # of at least two indistinguishable leaves, storing their multiplicity.
        self.leaves = defaultdict(dict)
        removed = set()
        for v, ns in enumerate(neighbors):
            if v in protected:
                continue
            groups = defaultdict(list)
            for w in ns:
                if z[w] == 1 and len(neighbors[w]) == 1:
                    groups[self.labels[w], self.bonds[v, w]].append(w)
            for key, group in groups.items():
                if len(group) > 1:
                    self.leaves[v][key] = group
                    removed.update(group)
        self.adj = {
            v: tuple(w for w in ns if w not in removed)
            for v, ns in enumerate(neighbors) if v not in removed
        }
        self.colors = {}
        palette = {}
        for v in self.adj:
            counts = tuple(sorted((k, len(ws)) for k, ws in self.leaves.get(v, {}).items()))
            key = self.labels[v], counts
            self.colors[v] = palette.setdefault(key, len(palette))

        self._refine_local_hands()

    def _refine_local_hands(self):
        # Each root sees the handedness of nearby frames whose slots are
        # distinguishable by (atom colour, distance to root). Keeping the
        # multiset at that root couples multiple signed frames in a cage.
        # Radius eight is only a pruning parameter; ties remain searchable.
        def distances(start):
            result = {start: 0}
            queue = [start]
            for v in queue:
                if result[v] < 8:
                    for w in self.adj[v]:
                        if w not in result:
                            result[w] = result[v] + 1
                            queue.append(w)
            return result

        observations = defaultdict(list)
        for v, frame in self.tetra.items():
            slot_distances = [distances(w) for w in frame]
            roots = set.intersection(*(set(ds) for ds in slot_distances))
            for root in roots:
                keys = [(self.colors[w], ds[root]) for w, ds in zip(frame, slot_distances)]
                if len(set(keys)) == len(frame):
                    hand = _odd(keys) ^ (self.tags[v] == _TETRA[1])
                    observations[root].append((self.colors[v], tuple(sorted(keys)), hand))
        palette = {}
        self.colors = {
            v: palette.setdefault((c, tuple(sorted(observations[v]))), len(palette))
            for v, c in self.colors.items()
        }

    def pins(self, swap, left, right):
        pairs = []
        for s, flip in enumerate((left, right)):
            t = s ^ swap
            pairs.append((self.axis[s], self.axis[t]))
            for j, port in enumerate(self.ports[s]):
                pairs.append((port, self.ports[t][j ^ flip]))
        pins = dict(pairs)
        if len(set(pins.values())) != len(pins) or any(pins[v] != w for v, w in pairs):
            return None
        return pins

    def verifies(self, pins, image):
        n = len(self.labels)
        if (pins is None or not isinstance(image, (list, tuple)) or len(image) != n
                or any(type(w) is not int for w in image) or set(image) != set(range(n))
                or any(image[v] != w for v, w in pins.items())):
            return False
        if any(self.labels[v] != self.labels[w] for v, w in enumerate(image)):
            return False
        for (u, v), label in self.bonds.items():
            if u < v and self.bonds.get((image[u], image[v])) != label:
                return False
        for v, frame in self.tetra.items():
            target = self.tetra[image[v]]
            if _odd([target.index(image[w]) for w in frame]) != (self.tags[v] != self.tags[image[v]]):
                return False
        for (u, v), alkene in self.alkenes.items():
            if (u, v) != alkene.ends:
                continue
            target = self.alkenes[image[u], image[v]]
            pair = tuple(image[w] for w in alkene.references)
            if image[u] != target.ends[0]:
                pair = pair[::-1]
            if target.same_for(pair) != alkene.same:
                return False
        return True

    def next_colors(self, colors, palette):
        # Once all four neighbor colours are distinguishable, the hand in
        # their sorted order is an invariant. A tied frame gives no such bit.
        # The analogous alkene bit uses the lower-coloured port at each end.
        stereo = {}
        for ends, alkene in self.alkenes.items():
            if ends == alkene.ends and all(colors[a] != colors[b] for a, b in alkene.ports):
                pair = tuple(min(ps, key=colors.__getitem__) for ps in alkene.ports)
                stereo[ends] = stereo[ends[::-1]] = alkene.same_for(pair)
        result = {}
        for v, ns in self.adj.items():
            hand = -1
            if v in self.tetra:
                frame = [colors[w] for w in self.tetra[v]]
                if len(set(frame)) == len(frame):
                    hand = _odd(frame) ^ (self.tags[v] == _TETRA[1])
            links = tuple(sorted((self.bonds[v, w], colors[w], stereo.get((v, w), -1)) for w in ns))
            key = colors[v], hand, links
            result[v] = palette.setdefault(key, len(palette))
        return result

    def refine(self, first, second):
        """Coupled refinement only splits cells and uses a common colour dictionary."""
        count = len(set(first.values()))
        while True:
            palette = {}
            first = self.next_colors(first, palette)
            second = self.next_colors(second, palette)
            if Counter(first.values()) != Counter(second.values()):
                return None
            if len(palette) == count:
                return first, second
            count = len(palette)

    def lift(self, first_cells, second_cells):
        image = [-1] * len(self.labels)
        for color, vs in first_cells.items():
            for v, w in zip(vs, second_cells[color], strict=True):
                image[v] = w
                for key, leaves in self.leaves.get(v, {}).items():
                    for a, b in zip(leaves, self.leaves[w][key], strict=True):
                        image[a] = b
        return tuple(image)


def _cells(colors):
    partition = defaultdict(list)
    for v, color in colors.items():
        partition[color].append(v)
    return partition


def _search(graph, pins, budget):
    if pins is None or any(graph.colors[v] != graph.colors[w] for v, w in pins.items()):
        return "excluded", None, 0
    if all(v == w for v, w in pins.items()):
        return "witness", tuple(range(len(graph.labels))), 0
    first, second = graph.colors.copy(), graph.colors.copy()
    for color, (v, w) in enumerate(pins.items(), start=max(first.values()) + 1):
        first[v] = second[w] = color

    def children(first, second, v, targets):
        fresh = max(first.values()) + 1
        for w in targets:
            a, b = first.copy(), second.copy()
            a[v] = b[w] = fresh
            yield a, b

    # Iterators keep sibling branches lazy and avoid Python recursion limits.
    stack = [iter(((first, second),))]
    states = 0
    while stack:
        node = next(stack[-1], None)
        if node is None:
            stack.pop()
            continue
        if states == budget:
            return "unknown", None, states
        states += 1
        refined = graph.refine(*node)
        if refined is None:
            continue
        first, second = refined
        a, b = _cells(first), _cells(second)
        # Try a full pairing of each cell in atom order. A failed proposal
        # discards no possibilities; individualize every compatible image.
        image = graph.lift(a, b)
        if graph.verifies(pins, image):
            return "witness", image, states
        ambiguous = [vs for vs in a.values() if len(vs) > 1]
        if ambiguous:
            v = min(ambiguous, key=len)[0]
            stack.append(children(first, second, v, b[first[v]]))
    return "excluded", None, states


def _orbit_count(actions):
    odd = [a.status for a in actions if a.exchanges_pairings]
    if "witness" in odd:
        return 1
    return None if "unknown" in odd else 2


def analyze_pairing(mol, bond_index, *, max_states=100_000):
    """Decide the two formal port-pairing orbits in the represented graph.

    Input is a connected localized molecule in the neutral fixed-valence domain
    of polycyclic_alkene_priority._graph, including its optional trigonal B.
    The normalized explicit-H indices (input atoms first) address every image.
    Enhanced groups and configurations outside tetrahedra and ordinary alkenes
    raise ValueError. Wedges must already have an atom tag. Slashes must support
    an explicit alkene record and agree with its carrier relation. Unassigned
    sites impose no constraints on handedness.

    For each of eight port bijections, 'witness' supplies an atom permutation,
    'excluded' means exhaustive failure, and 'unknown' means the shared search
    budget ran out. A state is a visited individualization/refinement node.
    Inconsistent pins and the identity can be resolved without a search node.
    orbit_count is 1 for an odd-flip witness, 2 when every odd-flip action is
    excluded, or None if an unresolved action can still change the answer.
    endpoint_fixed_orbit_count applies the same test to the subgroup fixing
    each focus carbon, i.e. after distinguishing one of the two ends.
    """
    if type(max_states) is not int or max_states < 0:
        raise ValueError("Expected a nonnegative search state budget")
    graph = _Graph(mol, bond_index)
    actions = []
    states = 0
    for flags in product((False, True), repeat=3):
        status, image, used = _search(graph, graph.pins(*flags), max_states - states)
        actions.append(PortAction(*flags, status, image, used))
        states += used
    return PairingResult(graph.axis, graph.ports, tuple(actions), _orbit_count(actions),
                         _orbit_count(a for a in actions if not a.swap_ends), states)


def verify_action(mol, bond_index, action):
    """Replay an action's image directly against all physical atoms, bonds and frames."""
    graph = _Graph(mol, bond_index)
    flags = action.swap_ends, action.flip_left, action.flip_right
    return (action.status == "witness" and all(type(f) is bool for f in flags)
            and graph.verifies(graph.pins(*flags), action.image))
