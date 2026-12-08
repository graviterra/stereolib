"""Replay the graph automorphisms, 3D circuit counts and isotope readout on closed alkene assemblies."""

from itertools import product
from pathlib import Path
from random import Random
import sys

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdDetermineBonds

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_circuit_stereo import CircuitReading, paired_paths, read_circuits, read_isotope_codes


def molecule(lengths):
    mol = Chem.RWMol()
    for _ in range(2 * len(lengths)):
        mol.AddAtom(Chem.Atom(6))
    for i in range(len(lengths)):
        mol.AddBond(2*i, 2*i+1, Chem.BondType.DOUBLE)
    for i, length in enumerate(lengths):
        for _ in range(2):
            sites = [2*i+1] + [mol.AddAtom(Chem.Atom(6)) for _ in range(length-1)]
            sites.append(2 * ((i+1) % len(lengths)))
            for a, b in zip(sites, sites[1:]):
                mol.AddBond(a, b, Chem.BondType.SINGLE)
    result = mol.GetMol()
    Chem.SanitizeMol(result)
    return result


def graph_orbits(mol):
    """Induce each actual carbon-graph automorphism on the pairs of alkene carriers."""
    axes, pairs = paired_paths(mol)
    carriers = {}
    for first, second in pairs:
        carriers[first[0]] = (first[1], second[1])
        carriers[first[-1]] = (first[-2], second[-2])
    axis_index = {frozenset(axis): i for i, axis in enumerate(axes)}
    actions = set()
    matches = mol.GetSubstructMatches(mol, uniquify=False, maxMatches=10000)
    assert len(matches) < 10000
    for permutation in matches:
        action = []
        for p, q in axes:
            u, v = permutation[p], permutation[q]
            swap_left = permutation[carriers[p][0]] == carriers[u][1]
            swap_right = permutation[carriers[q][0]] == carriers[v][1]
            action.append((axis_index[frozenset((u, v))], swap_left != swap_right))
        actions.add(tuple(action))
    pending = set(product((False, True), repeat=len(axes)))
    orbits = []
    while pending:
        source = next(iter(pending))
        orbit = set()
        for action in actions:
            image = [None] * len(axes)
            for value, (dest, swap) in zip(source, action, strict=True):
                image[dest] = value != swap
            orbit.add(tuple(image))
        assert orbit <= pending
        pending -= orbit
        orbits.append(orbit)
    return orbits


def check_graphs():
    # OPSIN 2.10.0 parses of the published diene, triene and tetraene names.
    for n, smiles in enumerate((
        "C12=C3CCC(=C(CC1)CC2)CC3",
        "C12=C3CCC(=C4CCC(=C(CC1)CC2)CC4)CC3",
        "C12=C3CCC(=C4CCC(=C5CCC(=C(CC1)CC2)CC5)CC4)CC3",
    ), 2):
        assert Chem.MolToSmiles(Chem.MolFromSmiles(smiles)) == Chem.MolToSmiles(molecule((3,)*n))
    for n in range(1, 7):
        for lengths in ((3,) * n, tuple(range(3, n+3))):
            orbits = graph_orbits(molecule(lengths))
            assert len(orbits) == 2 and all(len(o) == 2**(n-1) for o in orbits)
            assert all(len({sum(bits) % 2 for bits in orbit}) == 1 for orbit in orbits)
    marked = molecule((3, 4, 5))
    _, pairs = paired_paths(marked)
    for pair in pairs[:2]:
        marked.GetAtomWithIdx(pair[0][1]).SetIsotope(13)
    assert len(graph_orbits(marked)) == 4
    for unsupported in ("C1=CCCCCCC1", "CC=C=C", "C1CCC1.C=C"):
        try:
            paired_paths(Chem.MolFromSmiles(unsupported))
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted unsupported skeleton {unsupported}")


def assignments(mol, axes):
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    bonds = [mol.GetBondBetweenAtoms(p, q) for p, q in axes]
    return tuple(b.GetProp("_CIPCode") if b.HasProp("_CIPCode") else None for b in bonds)


def check_quantum_model(sdf, expected):
    mol = Chem.SDMolSupplier(str(sdf), removeHs=False)[0]
    xyz = Chem.MolFromXYZFile(str(sdf.with_suffix(".xyz")))
    rdDetermineBonds.DetermineConnectivity(xyz)
    def edges(m):
        return {frozenset((b.GetBeginAtomIdx(), b.GetEndAtomIdx())) for b in m.GetBonds()}
    assert [a.GetSymbol() for a in mol.GetAtoms()] == [a.GetSymbol() for a in xyz.GetAtoms()]
    assert edges(mol) == edges(xyz)
    mol.RemoveAllConformers()
    mol.AddConformer(xyz.GetConformer())
    assert read_circuits(mol) == expected
    vibrations = [line.split() for line in sdf.with_suffix(".vibspectrum").read_text().splitlines()
                  if line.strip() and line.strip()[0].isdigit()]
    assert len(vibrations) == 3 * mol.GetNumAtoms()
    assert sum(row[-1] == "-" and abs(float(row[1])) < 0.01 for row in vibrations) == 6
    physical = [float(row[2]) for row in vibrations if row[-1] != "-"]
    assert len(physical) == len(vibrations) - 6 and min(physical) > 0


def check_text_readout(mol, expected, rng):
    axes, pairs = paired_paths(mol)
    for _ in range(128):
        labelled = Chem.Mol(mol)
        for first, second in pairs:
            size = len(first) - 2
            # Sampling two distinct words guarantees strict isotope ranking at this pair.
            words = rng.sample(range(2**size), 2)
            for path, word in zip((first, second), words, strict=True):
                for bit, site in enumerate(path[1:-1]):
                    if word & (1 << bit):
                        labelled.GetAtomWithIdx(site).SetIsotope(13)
        assert set(assignments(labelled, axes)) <= {"E", "Z"}
        parsed = Chem.MolFromSmiles(Chem.MolToSmiles(labelled))
        assert not parsed.GetNumConformers() and read_isotope_codes(parsed) == expected
    if len(axes) == 3:
        labelled = Chem.Mol(mol)
        for i in (29, 30, 10, 19):
            labelled.GetAtomWithIdx(i).SetIsotope(13)
        wanted = ("Z", "Z", "Z") if expected.same_side_circuits == 1 else ("E", "Z", "Z")
        assert assignments(labelled, axes) == wanted
        assert read_isotope_codes(Chem.MolFromSmiles(Chem.MolToSmiles(labelled))) == expected
        Chem.RemoveStereochemistry(labelled)
        try:
            read_isotope_codes(labelled)
        except ValueError as error:
            assert "specified E/Z" in str(error)
        else:
            raise AssertionError("unspecified alkene configurations accepted")


def check_models(lengths, expected_keys):
    smiles = []
    checks = 0
    prefix = "-".join(map(str, lengths))
    rng = Random(1986)
    for name, circuits, key in zip(("two", "one"), (2, 1), expected_keys, strict=True):
        sdf = ROOT / "docs/papers/data/alkene-circuits" / f"{prefix}-{name}.sdf"
        mol = Chem.SDMolSupplier(str(sdf))[0]
        expected = CircuitReading(len(lengths), circuits)
        assert read_circuits(mol) == expected
        check_quantum_model(sdf, expected)
        check_text_readout(mol, expected, rng)
        axes, pairs = paired_paths(mol)
        assert assignments(mol, axes) == (None,) * len(axes)
        assert Chem.MolToInchiKey(mol) == key
        smiles.append(Chem.MolToSmiles(mol))
        for _ in range(12):
            order = list(range(mol.GetNumAtoms()))
            rng.shuffle(order)
            shuffled = Chem.RenumberAtoms(mol, order)
            assert read_circuits(shuffled) == expected
            assert Chem.MolToInchiKey(shuffled) == key
        # Choose precisely one methylene anywhere in each pair of paths.
        sites = [first[1:-1] + second[1:-1] for first, second in pairs]
        for marked in product(*sites):
            labelled = Chem.Mol(mol)
            for idx in marked:
                labelled.GetAtomWithIdx(idx).SetIsotope(13)
            codes = assignments(labelled, axes)
            assert set(codes) <= {"E", "Z"} and codes.count("E") % 2 == 2-circuits, (marked, codes)
            checks += 1
    assert smiles[0] == smiles[1]
    print(f"{prefix}: {checks} complete isotope placements on the two coordinate models")


if __name__ == "__main__":
    print("RDKit", rdBase.rdkitVersion)
    check_graphs()
    check_models((5, 6, 7), ("XFSPMFOWYUHZOI-SMYNYYJQSA-N", "XFSPMFOWYUHZOI-SEUARUHQSA-N"))
    check_models((4, 5, 6, 7), ("KCIWGLSFKDHXFL-DPEOCJOMSA-N", "KCIWGLSFKDHXFL-JMVJMCGHSA-N"))
