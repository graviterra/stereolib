"""Emit deterministic explicit-atom cases for the independent Centres rule oracle."""

import sys
from itertools import combinations
from pathlib import Path
from random import Random

from check_polycyclic_isotope_priority import (
    A,
    B,
    U,
    V,
    W,
    exocyclic,
    middle_swap_graph,
)
from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import (
    _blocks,
    _compare,
    _graph,
    _isotope_offsets,
    _state_graph,
)

ARMS = {
    "cyclopropyl": "C1CC1",
    "cyclobutyl": "C1CCC1",
    "spiro": "C1CC2(CC2)C1",
    "bridged": "C1CC2CC1C2",
    "joined-rings": "C1CC1C2CC2",
    "cyclic-ketone": "C1CC(=O)C1",
    "ester": "C(=O)OC",
    "alkynyl": "C#CC",
    "nitrile": "CC#N",
    "haloalkyl": "C(Cl)(Br)C(F)I",
    "thioether": "CSCC",
    "fork": "C(CO)CO",
}
MASSES = {
    1: (1, 2, 3),
    6: (11, 12, 13, 14),
    7: (14, 15),
    8: (16, 17, 18),
    9: (18, 19),
    16: (32, 33, 34, 36),
    17: (35, 37),
    35: (79, 81),
    53: (125, 127),
}


def mirrored_sites(mol, second):
    """SMILES traversal creates equal contiguous blocks of heavy atoms before AddHs."""
    pairs = []
    for left in range(1, second):
        right = left + second - 1
        pairs.append((left, right))
        hydrogens = [
            [
                n.GetIdx()
                for n in mol.GetAtomWithIdx(i).GetNeighbors()
                if n.GetAtomicNum() == 1
            ]
            for i in (left, right)
        ]
        pairs.extend(zip(*hydrogens, strict=True))
    return pairs


def emit(name, mol, root, starts, internal):
    mol, elements, adj, extra = _graph(mol)
    blocks = _blocks(adj)
    offsets = _isotope_offsets(mol)
    queries = []
    for focus, neighbors in ((root, starts), (internal, adj[internal])):
        labels, marks, edges, tops, _, height, masses = _state_graph(
            elements, adj, blocks, extra, focus, neighbors, 4000, offsets
        )
        for i, j in combinations(range(len(neighbors)), 2):
            args = labels, marks, edges, (tops[i], tops[j]), height
            sign1 = _compare(*args)[1]
            sign2 = _compare(*args, masses)[1]
            queries.append(f"{focus}:{neighbors[i]}:{neighbors[j]}:{sign1}:{sign2}")
    atoms = ",".join(f"{a.GetAtomicNum()}:{a.GetIsotope()}" for a in mol.GetAtoms())
    bonds = ",".join(
        f"{b.GetBeginAtomIdx()}:{b.GetEndAtomIdx()}:{int(b.GetBondTypeAsDouble())}"
        for b in mol.GetBonds()
    )
    print(name, atoms, bonds, ";".join(queries), sep="\t")


def middle_pairings():
    for n in (*range(2, 13), 32):
        for swapped in (False, True):
            tetra = middle_swap_graph(n, swapped)
            alkene, _ = exocyclic(tetra)
            for geometry, mol in (("tetra", tetra), ("alkene", alkene)):
                for marks in ((), (A,), (B,), (A, B)):
                    specimen = Chem.Mol(mol)
                    for atom in (A, B):
                        specimen.GetAtomWithIdx(atom).SetIsotope(
                            13 if atom in marks else 0
                        )
                    emit(
                        f"pairing-{n}-{swapped}-{geometry}-{marks}",
                        specimen,
                        W,
                        (U, V),
                        U,
                    )


def main():
    middle_pairings()
    rng = Random(586134)
    for name, arm in ARMS.items():
        base = Chem.AddHs(Chem.MolFromSmiles(f"C({arm})({arm})(F)Cl"))
        left, right, *_ = [a.GetIdx() for a in base.GetAtomWithIdx(0).GetNeighbors()]
        pairs = mirrored_sites(base, right)
        for sample in range(32):
            mol = Chem.Mol(base)
            mode = sample % 4
            for a, b in pairs:
                numbers = MASSES[mol.GetAtomWithIdx(a).GetAtomicNum()]
                if mode == 0:
                    masses = (rng.choice(numbers) if rng.random() < 0.4 else 0,) * 2
                else:
                    masses = tuple(
                        rng.choice(numbers) if rng.random() < 0.35 else 0
                        for _ in (a, b)
                    )
                if mode == 2:
                    masses = (0, masses[1])
                for site, mass in zip((a, b), masses, strict=True):
                    mol.GetAtomWithIdx(site).SetIsotope(mass)
            # Probe internal neighbours as well, including bonds next to closure sites.
            internal = rng.randrange(left, right)
            permutation = list(range(mol.GetNumAtoms()))
            rng.shuffle(permutation)
            mol = Chem.RenumberAtoms(mol, permutation)
            emit(
                f"{name}-{sample:02d}",
                mol,
                permutation.index(0),
                tuple(map(permutation.index, (left, right))),
                permutation.index(internal),
            )


if __name__ == "__main__":
    main()
