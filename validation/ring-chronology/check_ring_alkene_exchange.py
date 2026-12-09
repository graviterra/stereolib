"""Compare graph orbits, literal directions, both perception modes and full Standard InChI."""
from collections import defaultdict
from itertools import product
from pathlib import Path
from random import Random
import sys

from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from check_alkene_network_switching import DATA, KEYS, LENGTHS, canonical, configure, network, read_geometry, read_tracer
from alkene_circuit_stereo import CircuitReading, read_circuits
from ring_alkene_exchange import from_geometry, literal_molecule, read_parent, recover


def refused(operation):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError("an incomplete or unsupported input was accepted")


def cage_records():
    records = defaultdict(set)
    base, arms = network(2, [(0, 1)]*3, LENGTHS)
    for hands in product(range(2), repeat=4):
        for bits in product(range(2), repeat=3):
            wanted = canonical(LENGTHS, hands, bits)
            inchi = Chem.MolToInchi(configure(base, arms, hands, bits))
            records[wanted].add(inchi)
            for marks in product((0, 1), (2, 3)):
                labelled = Chem.MolToSmiles(configure(base, arms, hands, bits, marks))
                assert read_tracer(Chem.MolFromSmiles(labelled)) == wanted
                assert labelled.count("[13C") == 2
                text = labelled.replace("[13C", "[C")
                assert read_parent(text) == wanted and Chem.MolToInchi(literal_molecule(text)) == inchi
    assert len(records) == 40 and all(len(v) == 1 for v in records.values())
    assert len(set.union(*records.values())) == 40
    return {k: next(iter(v)) for k, v in records.items()}


def exchange_cases(records, legacy):
    Chem.SetUseLegacyStereoPerception(legacy)
    ordinary = set()
    successes = 0
    rng = Random(1977)
    encoded = set()
    for wanted, inchi in records.items():
        result = recover(inchi)
        encoded.add(result.smiles)
        assert result.configuration == wanted
        assert Chem.MolToInchi(literal_molecule(result.smiles)) == inchi
        imported = Chem.MolFromInchi(inchi)
        smiles = Chem.MolToSmiles(imported)
        ordinary.add(smiles)
        success = Chem.MolToInchi(Chem.MolFromSmiles(smiles)) == inchi
        if success:
            assert read_parent(smiles) == wanted
        successes += success
        order = list(range(imported.GetNumAtoms()))
        rng.shuffle(order)
        if not legacy:
            permuted = Chem.MolToSmiles(Chem.RenumberAtoms(imported, order))
            assert read_parent(permuted) == wanted
    assert len(encoded) == 40
    assert (len(ordinary), successes) == ((16, 8) if legacy else (40, 40))
    direct_smiles = set()
    direct_matches = 0
    for name, key in KEYS.items():
        m = Chem.SDMolSupplier(str(DATA / f"{name}.sdf"), removeHs=False)[0]
        text = Chem.MolToSmiles(Chem.RemoveHs(m))
        direct_smiles.add(text)
        direct_matches += Chem.MolToInchi(Chem.MolFromSmiles(text)) == Chem.MolToInchi(m)
        state = read_geometry(m)
        assert recover(records[state]) == from_geometry(m)
        assert Chem.InchiToInchiKey(records[state]) == f"HRBADUQETDAUNC-{key}SA-N"
    assert (len(direct_smiles), direct_matches) == ((1, 0) if legacy else (4, 4))
    for filename in sorted(DATA.with_name("alkene-circuits").glob("*.sdf")):
        m = Chem.SDMolSupplier(str(filename), removeHs=False)[0]
        assert from_geometry(m).configuration == read_circuits(m)
    for mark, count, key in [("/", 1, "QURGRASLSA"), ("\\", 2, "DQRAZIAOSA")]:
        original = "C1CCCCCCCCC/C2=C" + mark + "1CCCCCCCCCC2"
        inchi = Chem.MolToInchi(literal_molecule(original))
        assert Chem.InchiToInchiKey(inchi) == f"BDIRZWDZIFMTFR-{key}-N"
        assert recover(inchi).configuration == CircuitReading(1, count)
        assert Chem.MolToInchi(Chem.MolFromSmiles(original)) != inchi
        refused(lambda: recover(inchi.split("/b")[0]))
        refused(lambda: read_parent(original.replace(mark + "1CCCC", "1CCCC")))
    print(f"legacy={legacy}: {len(ordinary)} stock strings, {successes}/40 stock full-InChI round trips; "
          "40/40 verified inversions, both historical isomers and eight 3D records")


if __name__ == "__main__":
    initial = Chem.GetUseLegacyStereoPerception()
    print("RDKit", rdBase.rdkitVersion, "InChI", rdinchi.GetInchiVersion())
    try:
        Chem.SetUseLegacyStereoPerception(True)
        records = cage_records()
        for legacy in (True, False):
            exchange_cases(records, legacy)
    finally:
        Chem.SetUseLegacyStereoPerception(initial)
