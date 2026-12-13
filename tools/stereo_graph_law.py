"""Compare two indexed hydrocarbon populations under one unknown graph map.

Inputs are strict 2D SDFs or iterables of RDKit molecules. Each record must
have the same indexed constitution within its population. The two files may
use different indexing. Require one connected neutral carbon skeleton with
implicit or atom-count hydrogens, single bonds and fully specified ordinary
C=C bonds only. No atom maps, isotope labels, queries, radicals, aromatic
bonds, cumulenes, tetrahedral stereo or enhanced stereo. SDF data fields and
titles are ignored. Each row counts once unless given a separate weight.

This tests annotated graphs. No 3D feasibility or stability is inferred.
The number of graph isomorphisms may grow exponentially. Enumeration stops
with an error if it exceeds --max-maps, even on identical inputs.
"""

import argparse
import json
from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from itertools import repeat
from math import isfinite, lcm
from os import PathLike
from pathlib import Path

from rdkit import Chem

_DEFAULT_LIMIT = 100_000
_BITS = {
    Chem.BondStereo.STEREOE: 1,
    Chem.BondStereo.STEREOTRANS: 1,
    Chem.BondStereo.STEREOZ: 0,
    Chem.BondStereo.STEREOCIS: 0,
}
_Source = str | PathLike | Iterable[Chem.Mol]


@dataclass(frozen=True)
class _Site:
    ends: tuple[int, int]
    ports: tuple[int, int]


def _sdf(path):
    # Require explicit delimiters. A truncated last record must not silently
    # disappear or merge into the preceding molecule's data fields.
    lines = []
    with Path(path).open("rb") as stream:
        for line in stream:
            if line.rstrip(b"\r\n") != b"$$$$":
                lines.append(line)
                continue
            ends = [i for i, s in enumerate(lines) if s.rstrip() == b"M  END"]
            if len(ends) != 1:
                raise ValueError("expected one complete mol block per SDF record")
            in_field = False
            for data in lines[ends[0] + 1 :]:
                if not data.strip():
                    in_field = False
                elif not in_field:
                    if not data.startswith(b">"):
                        raise ValueError("unexpected text after SDF mol block")
                    in_field = True
            block = b"".join(lines[: ends[0] + 1])
            mol = Chem.MolFromMolBlock(block, removeHs=False, strictParsing=True)
            if mol is None:
                raise ValueError("invalid SDF molecule")
            yield mol
            lines = []
    if any(line.strip() for line in lines):
        raise ValueError("unterminated SDF record")


def _validate(mol):
    if not isinstance(mol, Chem.Mol) or not mol.GetNumAtoms():
        raise ValueError("expected a nonempty RDKit molecule")
    mol = Chem.Mol(mol)
    if (
        len(Chem.GetMolFrags(mol)) != 1
        or mol.GetStereoGroups()
        or Chem.GetMolSubstanceGroups(mol)
    ):
        raise ValueError(
            "expected one connected molecule without stereo or substance groups"
        )
    for atom in mol.GetAtoms():
        if (
            atom.GetAtomicNum() != 6
            or atom.GetFormalCharge()
            or atom.GetIsotope()
            or atom.GetAtomMapNum()
            or atom.HasProp("molParity")
            or atom.HasQuery()
            or atom.GetNumRadicalElectrons()
            or atom.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
        ):
            raise ValueError("expected plain carbon atoms without tetrahedral marks")
    Chem.SanitizeMol(mol)
    if any(
        a.GetNumRadicalElectrons() or a.GetTotalValence() != 4 for a in mol.GetAtoms()
    ):
        raise ValueError("expected closed-shell tetravalent carbons")
    doubles = {
        b.GetIdx() for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE
    }
    for info in Chem.FindPotentialStereo(mol):
        if (
            info.type != Chem.StereoType.Bond_Double
            or info.specified != Chem.StereoSpecified.Specified
        ):
            raise ValueError("unsupported or unspecified potential stereo")
        doubles.discard(info.centeredOn)
    if doubles:
        raise ValueError("every double bond must be stereogenic")
    return mol


def _drawing(mol):
    conf = mol.GetConformer()
    points = [conf.GetAtomPosition(i) for i in range(mol.GetNumAtoms())]
    if conf.Is3D() or any(
        p.z or not isfinite(p.x) or not isfinite(p.y) for p in points
    ):
        raise ValueError("expected finite 2D SDF coordinates")
    return points


def _side(points, i, j, k):
    a, b, c = (points[t] for t in (i, j, k))
    area = (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)
    if not isfinite(area) or abs(area) < 1e-10:
        raise ValueError("ambiguous double bond geometry")
    return area > 0


def _site(bond, drawing):
    # Compare low-index ports. Changing the selected substituent on one
    # end reverses the cis/trans relation independently of CIP priorities.
    refs = tuple(bond.GetStereoAtoms())
    if bond.GetStereo() not in _BITS or len(refs) != 2:
        raise ValueError("each double bond needs assigned local stereo")
    bit = _BITS[bond.GetStereo()]
    ends = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
    ports = {}
    sides = []
    for i, j, ref in zip(ends, ends[::-1], refs, strict=True):
        atom = bond.GetOwningMol().GetAtomWithIdx(i)
        nbrs = sorted(a.GetIdx() for a in atom.GetNeighbors() if a.GetIdx() != j)
        if ref not in nbrs or len(nbrs) + atom.GetTotalNumHs() != 2:
            raise ValueError("expected two substituents on each alkene end")
        ports[i] = nbrs[0]
        bit ^= ref != nbrs[0]
        if drawing:
            signs = [_side(drawing, *ends, k) for k in nbrs]
            if len(set(signs)) != len(signs):
                raise ValueError("substituents on one end must lie on opposite sides")
            sides.append(signs[0])
    if drawing and bit != (sides[0] != sides[1]):
        raise ValueError("drawing and assigned alkene stereo disagree")
    pair = tuple(sorted(ends))
    return _Site(pair, tuple(ports[i] for i in pair)), bit


def _state(mol, from_sdf):
    drawing = _drawing(mol) if from_sdf else None
    edges = set()
    bits = {}
    for bond in mol.GetBonds():
        if (
            bond.HasQuery()
            or bond.GetIsAromatic()
            or bond.GetBondDir()
            not in (
                Chem.BondDir.NONE,
                Chem.BondDir.ENDUPRIGHT,
                Chem.BondDir.ENDDOWNRIGHT,
            )
            or bond.HasProp("_MolFileBondStereo")
            or bond.HasProp("_MolFileBondCfg")
        ):
            raise ValueError("unsupported bond or bond marking")
        if bond.GetBondType() == Chem.BondType.DOUBLE:
            site, bit = _site(bond, drawing)
            bits[site] = bit
        elif (
            bond.GetBondType() != Chem.BondType.SINGLE
            or bond.GetStereo() != Chem.BondStereo.STEREONONE
        ):
            raise ValueError("only ordinary single and double bonds supported")
        edges.add(tuple(sorted((bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()))))
    sites = tuple(sorted(bits, key=lambda site: site.ends))
    return edges, sites, sum(bits[s] << i for i, s in enumerate(sites))


def _population(source, counts):
    from_sdf = isinstance(source, (str, PathLike))
    records = _sdf(source) if from_sdf else source
    pairs = (
        zip(records, repeat(1)) if counts is None else zip(records, counts, strict=True)
    )
    graph = None
    rows = Counter()
    for record, count in pairs:
        if type(count) is not int or count <= 0:
            raise ValueError("expected positive integer multiplicities")
        mol = _validate(record)
        edges, sites, state = _state(mol, from_sdf)
        if graph is None:
            graph, topology, positions = mol, edges, sites
        elif edges != topology or sites != positions:
            raise ValueError("indexed constitution differs within one population")
        rows[state] += count
    if graph is None:
        raise ValueError("empty population")
    return graph, positions, rows


def _maps(left, right, limit):
    if type(limit) is not int or not 1 <= limit < 2**32 - 1:
        raise ValueError("invalid map limit")
    if (
        left.GetNumAtoms() != right.GetNumAtoms()
        or left.GetNumBonds() != right.GetNumBonds()
    ):
        raise ValueError("different constitutions")
    maps = right.GetSubstructMatches(
        left, uniquify=False, useChirality=False, maxMatches=limit + 1
    )
    if not maps:
        raise ValueError("non-isomorphic carbon skeletons or bond orders")
    if len(maps) > limit:
        raise ValueError("graph map limit exceeded")
    return maps


def _action(mapping, sites, target):
    permutation = []
    flips = 0
    for site in sites:
        a, b = (mapping[i] for i in site.ends)
        ports = tuple(mapping[i] for i in site.ports)
        if a > b:
            a, b = b, a
            ports = ports[::-1]
        index, (u, v) = target[a, b]
        permutation.append(1 << index)
        if (ports[0] != u) ^ (ports[1] != v):
            flips |= 1 << index
    return permutation, flips


def _move(pop, action):
    permutation, flips = action
    moved = {}
    for state, count in pop.items():
        word = flips
        while state:
            bit = state & -state
            word ^= permutation[bit.bit_length() - 1]
            state ^= bit
        moved[word] = count
    return moved


def _dot(x, y):
    return sum(c * y.get(s, 0) for s, c in x.items())


def _difference(terms, order, total):
    # Distinct nonzero dot products give a nonsingular scaled Vandermonde
    # matrix at exponents 1..d. Equality of all moments is impossible here:
    # the largest self-overlap strictly exceeds every cross-overlap.
    dots = [(t, c) for t, c in terms.items() if t and c]
    for k in range(1, len(dots) + 1):
        delta = sum(c * t**k for t, c in dots)
        if delta < 0:
            raise ArithmeticError("negative squared distance")
        if delta:
            gap = Fraction(delta, order * total ** (2 * k))
            value = str(Decimal(gap.numerator))
            if gap.denominator != 1:
                value += "/" + str(Decimal(gap.denominator))
            return k, value
    raise ArithmeticError("all moments agree without a common map")


def indexed_action(source: _Source, *, max_maps: int = _DEFAULT_LIMIT):
    """Recover the full atom-map action on a closed library of distinct records.

    Keys are atom permutations and values are the induced state permutations,
    both in source-to-destination convention. No input map or label is assumed.
    """
    graph, sites, population = _population(source, None)
    if any(c != 1 for c in population.values()):
        raise ValueError("library contains repeated indexed records")
    positions = {state: i for i, state in enumerate(population)}
    target = {s.ends: (i, s.ports) for i, s in enumerate(sites)}
    actions = {}
    for mapping in _maps(graph, graph, max_maps):
        moved = _move(population, _action(mapping, sites, target))
        if moved.keys() != population.keys():
            raise ValueError("library is not closed under all graph maps")
        actions[mapping] = tuple(positions[state] for state in moved)
    return actions


def compare(
    left: _Source,
    right: _Source,
    left_counts: Iterable[int] | None = None,
    right_counts: Iterable[int] | None = None,
    *,
    max_maps: int = _DEFAULT_LIMIT,
) -> dict:
    """Return a zero-based left-to-right map or first differing iid order.

    Optional counts are parallel to the records. The squared distance is
    between the two group-averaged probability tensors, in the basis of
    ordered indexed states. All atom maps contribute, including those with
    identical actions. Non-isomorphic input graphs raise ValueError.
    """
    a, sites, x = _population(left, left_counts)
    b, other, y = _population(right, right_counts)
    maps = _maps(a, b, max_maps)
    result = {"map_count": len(maps), "left_states": len(x), "right_states": len(y)}
    nx, ny = sum(x.values()), sum(y.values())
    total = lcm(nx, ny)
    x = {s: c * (total // nx) for s, c in x.items()}
    y = {s: c * (total // ny) for s, c in y.items()}
    target = {s.ends: (i, s.ports) for i, s in enumerate(other)}
    # Fix a reference alignment h. For each g: left -> right, h^-1 g
    # runs through the left group and g h^-1 through the right group.
    inverse = [0] * len(maps[0])
    for i, j in enumerate(maps[0]):
        inverse[j] = i
    x0 = _move(x, _action(maps[0], sites, target))
    y0 = _move(
        y, _action(inverse, other, {s.ends: (i, s.ports) for i, s in enumerate(sites)})
    )
    terms = Counter()
    for mapping in maps:
        action = _action(mapping, sites, target)
        moved = _move(x, action)
        if moved == y:
            return dict(result, map=mapping, first_difference=None)
        terms[_dot(moved, y)] -= 2
        terms[_dot(moved, x0)] += 1
        terms[_dot(_move(y0, action), y)] += 1
    k, distance = _difference(terms, len(maps), total)
    return dict(result, map=None, first_difference=k, squared_tensor_distance=distance)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    parser.add_argument("--max-maps", type=int, default=_DEFAULT_LIMIT)
    args = parser.parse_args()
    try:
        answer = compare(args.left, args.right, max_maps=args.max_maps)
    except (ValueError, OSError, RuntimeError) as exc:
        parser.error(str(exc))
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
