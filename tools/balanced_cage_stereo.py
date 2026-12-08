"""Read isotope-ranked or collectively paired alkene geometry in a balanced four-arc cage."""

import argparse
import json
from dataclasses import asdict, dataclass
from math import isfinite

from rdkit import Chem


@dataclass(frozen=True)
class Reading:
    kind: str
    isotope_ez: str | None = None
    heavier_arc_pairing: str | None = None


def sphere_key(first, second):
    """Two words, senior first, compared one sphere (one pair of bits) at a time."""
    high, low = sorted((first, second), reverse=True)
    return tuple(zip(high, low, strict=True))


def classify(rows, diagonal_cis):
    """Words run from the short-tail end. No distinction is inferred from atom indices."""
    (a, b), (c, d) = rows
    left = sphere_key(a, b), sphere_key(c, d)
    right = sphere_key(a[::-1], c[::-1]), sphere_key(b[::-1], d[::-1])
    if left[0] != left[1] and right[0] != right[1]:
        diagonal = (left[0] > left[1]) == (right[0] > right[1])
        return Reading("ranked", isotope_ez="Z" if diagonal == diagonal_cis else "E")
    if a == d and b == c and a != b:
        same_side = (a > b) == diagonal_cis
        return Reading("coupled", heavier_arc_pairing="cis" if same_side else "trans")
    return Reading("exchangeable")


def _require(test, message):
    if not test:
        raise ValueError(message)


def _exterior(mol):
    carbons = {}
    isotopes = {}
    double = []
    for atom in mol.GetAtoms():
        _require(atom.GetFormalCharge() == 0 and atom.GetNumRadicalElectrons() == 0,
                 "expected a neutral closed-shell hydrocarbon")
        if atom.GetAtomicNum() == 1:
            _require(atom.GetIsotope() == 0 and atom.GetDegree() == 1
                     and atom.GetNeighbors()[0].GetAtomicNum() == 6,
                     "expected ordinary hydrogens attached to carbon")
            continue
        _require(atom.GetAtomicNum() == 6 and atom.GetIsotope() in (0, 12, 13)
                 and atom.GetTotalValence() == 4, "expected tetravalent 12C/13C framework")
        idx = atom.GetIdx()
        carbons[idx] = [v.GetIdx() for v in atom.GetNeighbors() if v.GetAtomicNum() == 6]
        isotopes[idx] = atom.GetIsotope()
    for bond in mol.GetBonds():
        if bond.GetBondType() == Chem.BondType.DOUBLE:
            double.append((bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()))
        else:
            _require(bond.GetBondType() == Chem.BondType.SINGLE, "unexpected bond order")
    _require(len(double) == 1, "expected a single C=C")
    _require(not {0, 12} <= set(isotopes.values()), "use one uniform light-carbon convention")
    p, q = double[0]

    def path(start, next_atom):
        chain = [start, next_atom]
        seen = set(chain)
        while len(carbons[chain[-1]]) == 2:
            x, = (i for i in carbons[chain[-1]] if i != chain[-2])
            _require(x not in seen, "cycle without a destination port")
            seen.add(x)
            chain.append(x)
        _require(len(carbons[chain[-1]]) == 3, "expected a three-way junction")
        return chain

    tails = [[path(end, i) for i in carbons[end] if i != other] for end, other in ((p, q), (q, p))]
    _require(all(len(pair) == 2 and len(pair[0]) == len(pair[1]) for pair in tails),
             "expected equal access tails at each end")
    _require(len(tails[0][0]) != len(tails[1][0]), "the two ends must have different tail lengths")
    if len(tails[0][0]) > len(tails[1][0]):
        tails.reverse()
        p, q = q, p
    left, right = tails
    ports = [t[-1] for t in left + right]
    _require(len({p, q, *ports}) == 6, "expected four distinct ports")
    segments = list(left + right)
    words = []
    interiors = set()
    for tail in left:
        routes = [path(tail[-1], i) for i in carbons[tail[-1]] if i != tail[-2]]
        dest = {route[-1]: route for route in routes}
        _require(set(dest) == set(ports[2:]), "expected one arc to each opposite port")
        row = []
        for port in ports[2:]:
            route = dest[port]
            segments.append(route)
            interiors.update(route[1:-1])
            row.append(tuple(isotopes[i] == 13 for i in route[1:-1]))
        words.append(row)
    _require(len({len(w) for row in words for w in row}) == 1, "expected four equal arc lengths")
    _require(all(isotopes[i] != 13 or i in interiors for i in carbons), "13C outside arc interiors")
    covered = [tuple(sorted((p, q)))]
    for segment in segments:
        covered.extend(tuple(sorted(edge)) for edge in zip(segment, segment[1:]))
    molecular_edges = {(a, b) for a, neighbors in carbons.items() for b in neighbors if a < b}
    _require(len(covered) == len(set(covered)) and set(covered) == molecular_edges
             and {x for edge in covered for x in edge} == set(carbons), "unexpected cage connectivity")
    return words, p, q, [t[1] for t in left], [t[1] for t in right]


def diagonal_same_side(mol, p, q, left, right):
    """Determine the unique same-side matching of two carriers at each end from 3D."""
    _require(mol.GetNumConformers() and mol.GetConformer().Is3D(), "expected 3D coordinates")
    xyz = mol.GetConformer().GetPositions()
    axis = xyz[q] - xyz[p]
    length = float(axis @ axis) ** 0.5
    _require(isfinite(length) and length > 0, "degenerate C=C")
    axis /= length

    def direction(end, atom):
        v = xyz[atom] - xyz[end]
        v -= axis * (v @ axis)
        norm = float(v @ v) ** 0.5
        _require(isfinite(norm) and norm > 1e-10, "degenerate attachment")
        return v / norm

    cosines = [direction(p, a) @ direction(q, b) for a in left for b in right]
    _require(all(isfinite(x) and abs(x) > 1e-8 for x in cosines), "ambiguous local frame")
    signs = [bool(x > 0) for x in cosines]
    _require(signs == [signs[0], not signs[0], not signs[0], signs[0]], "inconsistent local frame")
    return signs[0]


def read_coordinates(mol):
    """Only constitution, isotope masses and the selected alkene frame enter the result."""
    words, p, q, left, right = _exterior(mol)
    return classify(words, diagonal_same_side(mol, p, q, left, right))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdf", help="3D SDF with singly or multiply isotope-labelled balanced cages")
    args = parser.parse_args()
    for number, molecule in enumerate(Chem.SDMolSupplier(args.sdf, removeHs=False), 1):
        if molecule is None:
            parser.exit(1, f"record {number}: invalid molecule\n")
        try:
            print(json.dumps(asdict(read_coordinates(molecule))))
        except ValueError as error:
            parser.exit(1, f"record {number}: {error}\n")
