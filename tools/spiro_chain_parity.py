"""Read tetrahedral configurations on a path or cycle of spiro rings.

Each ring has two unbranched paths between successive poles, ordered by the
number of internal CH2 atoms. A direct bond counts as zero. Exchanging two
equal paths flips both endpoint hands. Their connected components therefore
carry a product of hands, free if any pole in the component is unspecified.
Open chains terminate in CH-halogen at both ends. The supplied coordinates
must include the terminal hydrogens. Signs refer to signed tetrahedral volumes
in matched path frames, as defined in the companion note.
"""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from math import prod
from pathlib import Path
from typing import NamedTuple

import numpy as np
from rdkit import Chem

HALOGENS = {9, 17, 35, 53}
TAG_SIGN = {Chem.ChiralType.CHI_TETRAHEDRAL_CCW: 1, Chem.ChiralType.CHI_TETRAHEDRAL_CW: -1}


@dataclass
class SpiroFrames:
    closed: bool
    sizes: tuple[int, ...]
    poles: dict[int, tuple[int, ...]]
    ends: tuple[int, ...] = ()
    cells: tuple[tuple[int, int], ...] = ()
    pole_order: tuple[int, ...] = ()


class SpiroKey(NamedTuple):
    """Canonical decorated skeleton; signs follow each component's first pole.

    A zero frees the component product. One orientation must transport all
    these component constraints simultaneously, including the free positions.
    """

    closed: bool
    ends: tuple[int, ...]
    cells: tuple[tuple[int, int], ...]
    component_signs: tuple[int, ...]


def _orientations(ends, cells, poles):
    """Reorient cells and poles together. Cell i starts at pole i."""
    if ends:
        yield ends, cells, poles
        yield ends[::-1], cells[::-1], poles[::-1]
    else:
        reverse_poles = poles[:1] + poles[:0:-1]
        for edges, vertices in ((cells, poles), (cells[::-1], reverse_poles)):
            for i in range(len(cells)):
                yield (), edges[i:] + edges[:i], vertices[i:] + vertices[:i]


def frames(mol):
    if mol is None or len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("Expected one connected molecule")
    if any(b.GetBondType() != Chem.BondType.SINGLE for b in mol.GetBonds()):
        raise ValueError("Expected saturated spiro cells")
    carbon = {}
    termini = {}
    for a in mol.GetAtoms():
        z = a.GetAtomicNum()
        if z not in {1, 6} | HALOGENS or a.GetIsotope() or a.GetFormalCharge() or a.GetNumRadicalElectrons():
            raise ValueError("Expected neutral, unmarked saturated carbon cells with optional halogen ends")
        neighbors = list(a.GetNeighbors())
        if z != 6:
            if len(neighbors) != 1 or neighbors[0].GetAtomicNum() != 6:
                raise ValueError("Expected terminal hydrogen or halogen")
            continue
        i = a.GetIdx()
        carbon[i] = [b.GetIdx() for b in neighbors if b.GetAtomicNum() == 6]
        hal = [b.GetIdx() for b in neighbors if b.GetAtomicNum() in HALOGENS]
        h = [b.GetIdx() for b in neighbors if b.GetAtomicNum() == 1]
        hs = a.GetTotalNumHs(includeNeighbors=True)
        spec = len(carbon[i]), len(hal), hs
        if spec == (2, 1, 1):
            termini[i] = (hal[0], h[0] if h else -1)
        elif spec not in {(2, 0, 2), (4, 0, 0)}:
            raise ValueError(f"Unsupported environment at carbon {i}")
    if len(termini) not in (0, 2):
        raise ValueError("Expected two ends or a closed cycle")
    poles = set(termini) | {i for i, c in carbon.items() if len(c) == 4}
    if len(poles) < (2 if termini else 3):
        raise ValueError("Insufficient distinct poles")

    # Both ends of a cell use the same path order, including when a path
    # spans several methylenes or atom serialization reverses its direction.
    pairs = defaultdict(list)
    for start in poles:
        for first in carbon[start]:
            previous, current = start, first
            length = 0
            while current not in poles:
                left, right = carbon[current]
                previous, current = current, right if left == previous else left
                length += 1
            if start == current:
                raise ValueError("Expected a path to a distinct pole")
            if start < current:
                pairs[start, current].append((first, previous, length))
    incident = defaultdict(list)
    cells = defaultdict(dict)
    for (start, end), paths in sorted(pairs.items()):
        if len(paths) != 2:
            raise ValueError("Each cell requires exactly two paths")
        # For unequal arms the short arm comes first at BOTH poles. At a
        # tie the arbitrary but shared order changes two frame signs together.
        ordered = sorted(paths, key=lambda p: (p[2], p[0]))
        cells[start][end] = cells[end][start] = tuple(p[2] for p in ordered)
        incident[start].append(tuple(p[0] for p in ordered))
        incident[end].append(tuple(p[1] for p in ordered))
    result = {}
    for i in sorted(poles):
        blocks = incident[i]
        if i in termini:
            blocks.append(termini[i])
        if len(blocks) != 2:
            raise ValueError("The spiro skeleton must be a single path or cycle")
        result[i] = blocks[0] + blocks[1]

    start = next(iter(termini or poles))
    order = [start]
    word = []
    prev, cur = start, next(iter(cells[start]))
    while True:
        word.append(cells[prev][cur])
        if cur == start:
            break
        order.append(cur)
        if cur in termini:
            break
        nxt, = [j for j in cells[cur] if j != prev]
        prev, cur = cur, nxt
    ends = ()
    if termini:
        ends = tuple(mol.GetAtomWithIdx(termini[i][0]).GetAtomicNum()
                     for i in (order[0], order[-1]))
    ends, word, order = min(_orientations(ends, tuple(word), tuple(order)))
    return SpiroFrames(not termini, tuple(sum(pair) + 2 for pair in word), result, ends,
                       word, order)


def _coordinate_hands(mol, layout):
    conf = mol.GetConformer()
    if not conf.Is3D():
        raise ValueError("Expected 3D coordinates")
    xyz = conf.GetPositions()
    if not np.isfinite(xyz).all():
        raise ValueError("Expected finite atomic coordinates")
    volumes = {}
    for next_pole, ports in layout.poles.items():
        if -1 in ports:
            raise ValueError("Supply explicit terminal hydrogen coordinates")
        a, b, c, d = xyz[list(ports)]
        matrix = np.array([a-d, b-d, c-d])
        det = np.linalg.det(matrix)
        # The same near-flat tetrahedron must pass or fail in every port order.
        diameter = max(np.linalg.norm(u - v) for u, v in combinations((a, b, c, d), 2))
        scale = diameter ** 3
        if not np.isfinite(det) or not scale or abs(det) <= 1e-7 * scale:
            raise ValueError("Coplanar or indeterminate pole geometry")
        weights = np.linalg.solve(matrix.T, xyz[next_pole] - d)
        if min(*weights, 1 - sum(weights)) <= 1e-7:
            raise ValueError("Pole lies on or outside its ligand tetrahedron")
        volumes[next_pole] = float(det)
    hands = {i: 1 if v > 0 else -1 for i, v in volumes.items()}
    return hands, min(map(abs, volumes.values()))


def coordinate_parity(mol, layout=None):
    """Return the total sign and minimum absolute volume (legacy interface)."""
    hands, minimum = _coordinate_hands(mol, frames(mol) if layout is None else layout)
    return prod(hands.values()), minimum


def _tag_hands(mol, layout):
    if any(group.GetGroupType() != Chem.StereoGroupType.STEREO_ABSOLUTE
           for group in mol.GetStereoGroups()):
        raise ValueError("Relative and mixture stereo groups require correlated assignments")
    signs = {}
    for i, ports in layout.poles.items():
        atom = mol.GetAtomWithIdx(i)
        if atom.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED:
            signs[i] = 0
            continue
        sign = TAG_SIGN.get(atom.GetChiralTag())
        if sign is None:
            raise ValueError("Expected a tetrahedral pole")
        indices = [a.GetIdx() for a in atom.GetNeighbors()]
        if -1 in ports:
            indices.append(-1)
        perm = [indices.index(j) for j in ports]
        odd = sum(x > y for x, y in combinations(perm, 2)) % 2
        signs[i] = -sign if odd else sign
    return signs


def tag_parity(mol, layout=None):
    """Return the total product, or None when any hand is unspecified."""
    return prod(_tag_hands(mol, frames(mol) if layout is None else layout).values()) or None


def _components(closed, cells):
    """Pole indices joined by equal cells, in order of first occurrence."""
    count = len(cells) if closed else len(cells) + 1
    groups = [[0]]
    for i in range(1, count):
        a, b = cells[i - 1]
        if a == b:
            groups[-1].append(i)
        else:
            groups.append([i])
    if closed and cells[-1][0] == cells[-1][1] and len(groups) > 1:
        groups[0].extend(groups.pop())
    return groups


def _component_actions(ends, cells, components):
    """Induced permutations on components for the surviving orientations."""
    owner = {v: j for j, group in enumerate(components) for v in group}
    actions = set()
    for oriented_ends, oriented_cells, order in _orientations(ends, cells, tuple(range(len(owner)))):
        if (oriented_ends, oriented_cells) == (ends, cells):
            actions.add(tuple(owner[order[group[0]]] for group in components))
    return actions


def _least_image(signs, actions):
    return min(tuple(signs[i] for i in action) for action in actions)


def _key(layout, hands):
    # frames() minimized the constitution. A whole two-port block swap is
    # even, so a surviving reversal or rotation only permutes the products.
    components = _components(layout.closed, layout.cells)
    signs = tuple(prod(hands[layout.pole_order[i]] for i in group) for group in components)
    actions = _component_actions(layout.ends, layout.cells, components)
    return SpiroKey(layout.closed, layout.ends, layout.cells, _least_image(signs, actions))


def completion_keys(key):
    """Return the frozenset of complete, unlabelled SpiroKeys allowed by a key.

    Enumerates exactly 2**q component assignments for q zero entries, even if
    many more individual tags were missing. Different decorated partial keys
    can have the same set once each completion can use its own skeleton map.
    """
    components = _components(key.closed, key.cells)
    actions = _component_actions(key.ends, key.cells, components)
    choices = [(-1, 1) if sign == 0 else (sign,) for sign in key.component_signs]
    return frozenset(key._replace(component_signs=_least_image(signs, actions))
                     for signs in product(*choices))


def tag_key(mol, layout=None):
    """Classify the entered component constraints up to skeleton symmetry.

    A missing tag allows either completion at that pole. This frees the
    product of its equal-cell component and leaves other products intact.
    """
    layout = frames(mol) if layout is None else layout
    return _key(layout, _tag_hands(mol, layout))


def coordinate_key(mol, layout=None):
    """Classify all pole hands measured from the supplied 3D coordinates."""
    layout = frames(mol) if layout is None else layout
    hands, _ = _coordinate_hands(mol, layout)
    return _key(layout, hands)


def read_smiles(smiles):
    mol = Chem.MolFromSmiles(smiles, sanitize=False)
    if mol is None:
        raise ValueError("Invalid SMILES")
    Chem.SanitizeMol(mol)
    return mol


def canonical_smiles(layout, parity):
    """Serialize a SpiroKey. Equal-only chains also accept the legacy scalar."""
    cells = layout.cells or tuple(((size - 2) // 2,) * 2 for size in layout.sizes)
    if isinstance(parity, SpiroKey):
        if (layout.closed, layout.ends, cells) != parity[:3]:
            raise ValueError("Key and molecular constitution disagree")
        signs = parity.component_signs
    else:
        if parity not in (-1, 1, None) or any(a != b for a, b in cells):
            raise ValueError("Supply a complete spiro key for mixed cells")
        signs = (parity or 0,)
    components = _components(layout.closed, cells)
    if len(signs) != len(components) or any(s not in (-1, 0, 1) for s in signs):
        raise ValueError("Invalid component signs")
    arms = [("C" * a, "C" * b) for a, b in cells]
    table = Chem.GetPeriodicTable()
    if layout.closed:
        smi = "[C@]123"
    else:
        smi = table.GetElementSymbol(layout.ends[0]) + "[C@H]1"
    # Use the shorter path to reach the next pole. Digits 1 and 4 alternate,
    # leaving digits 2 and 3 for the final two bonds of a cyclic skeleton.
    forward_arms = arms[:-1] if layout.closed else arms
    for i, (short, long) in enumerate(forward_arms):
        old, new = ("1", "4") if i % 2 == 0 else ("4", "1")
        if not layout.closed and i == len(arms) - 1:
            smi += short + "[C@H](" + table.GetElementSymbol(layout.ends[1]) + ")" + long + old
        elif layout.closed and i == len(arms) - 2:
            final_short, final_long = arms[-1]
            smi += short + "[C@]" + ("" if final_short else "2") + "(" + long + old + ")"
            if final_short:
                smi += "(" + final_short + "2)"
            smi += final_long + "3"
        else:
            smi += short + "[C@]" + new + "(" + long + old + ")"

    # The baseline's atom indices list poles in traversal order, even when
    # a direct path contributes no atoms. Calibrate its literal @ tags in
    # the reader's matched frames before editing one hand per component.
    baseline = read_smiles(smi)
    baseline_layout = frames(baseline)
    baseline_hands = _tag_hands(baseline, baseline_layout)
    hands = [baseline_hands[i] for i in sorted(baseline_hands)]
    pieces = smi.split("@")
    replacements = ["@"] * len(hands)
    for group, desired in zip(components, signs):
        if desired == 0:
            for i in group:
                replacements[i] = ""
        elif prod(hands[i] for i in group) != desired:
            replacements[group[0]] = "@@"
    result = pieces[0] + "".join(tag + piece for tag, piece in zip(replacements, pieces[1:]))
    return result.replace("[CH]", "C").replace("[C]", "C")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--smiles", help="Read the tetrahedral tags as entered")
    group.add_argument("--sdf", type=Path, help="Read signed volumes independently of any stereo tags")
    args = parser.parse_args()
    try:
        records = ([read_smiles(args.smiles)] if args.smiles else
                   Chem.SDMolSupplier(str(args.sdf), removeHs=False, sanitize=False))
        for index, mol in enumerate(records, start=1):
            if mol is None:
                raise ValueError(f"Unreadable record {index}")
            if args.sdf:
                Chem.SanitizeMol(mol)
            layout = frames(mol)
            key = tag_key(mol, layout) if args.smiles else coordinate_key(mol, layout)
            signs = ",".join(f"{s:+d}" if s else "unspecified" for s in key.component_signs)
            name = mol.GetProp("_Name") if mol.HasProp("_Name") else str(index)
            print(name, "closed" if layout.closed else "open", len(layout.sizes),
                  signs, canonical_smiles(layout, key), sep="\t")
    except (ValueError, RuntimeError) as e:
        parser.exit(1, str(e) + "\n")
