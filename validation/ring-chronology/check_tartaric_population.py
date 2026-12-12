#!/usr/bin/env python3
"""Verify exact mixture features for the three unlabelled tartaric acid stereoisomers.

The two features are abstract counts of site configurations in a molecular model.
OpenStax Organic Chemistry §§5.7–5.8 describe the stereoisomers and the optical
inactivity of both meso material and an equimolar enantiomer mixture.
PubChem CIDs in RECORDS independently identify the structures.
Run with RDKit and its InChI support. --export writes the SDF and TSV under tmp/.
"""

import argparse
import csv
from fractions import Fraction
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


RECORDS = {
    # Descriptor pair in the displayed chain traversal: templates, PubChem CID, standard key.
    "RR": ("@", "@@", 444305, "FEWJPZIEWOKRBE-JCYAYHJZSA-N"),
    "SS": ("@@", "@", 439655, "FEWJPZIEWOKRBE-LWMBPPNESA-N"),
    "RS": ("@", "@", 447315, "FEWJPZIEWOKRBE-XIXRPRMCSA-N"),
    "SR": ("@@", "@@", 447315, "FEWJPZIEWOKRBE-XIXRPRMCSA-N"),
}
EXPORT = Path(__file__).resolve().parents[2] / "tmp/stereo-population/tartrate"


def cip_pairs(mol):
    for atom in mol.GetAtoms():
        if atom.HasProp("_CIPCode"):
            atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return [(a.GetIdx(), a.GetProp("_CIPCode")) for a in mol.GetAtoms() if a.HasProp("_CIPCode")]


def features(labels):
    return Fraction(labels.count("R"), 2), int(labels[0] == labels[1])


def check_molecules():
    models = {}
    identities = {}
    for word, (left, right, _, key) in RECORDS.items():
        mol = Chem.MolFromSmiles(f"O=C(O)[C{left}H](O)[C{right}H](O)C(=O)O")
        assert cip_pairs(mol) == [(3, word[0]), (5, word[1])]
        assert Chem.MolToInchiKey(mol) == key
        inchi = Chem.MolToInchi(mol)
        recovered = (Chem.MolFromInchi(inchi), Chem.MolFromMolBlock(Chem.MolToMolBlock(mol)),
                     Chem.MolFromSmiles(Chem.MolToSmiles(mol)))
        for restored in recovered:
            assert Chem.MolToInchi(restored) == inchi
            assert sorted(label for _, label in cip_pairs(restored)) == sorted(word)
        models[word] = mol
        identities[word] = Chem.MolToSmiles(mol), inchi
    assert identities["RS"] == identities["SR"] and len(set(identities.values())) == 3
    # Map the same meso molecule onto the alternate traversal, exchanging its two centres.
    matches = models["SR"].GetSubstructMatches(models["RS"], useChirality=True, uniquify=False)
    assert any((mapping[3], mapping[5]) == (5, 3) for mapping in matches)
    assert not models["SS"].HasSubstructMatch(models["RR"], useChirality=True)
    assert models["SS"].HasSubstructMatch(models["RR"], useChirality=False)
    unspecified = Chem.MolFromSmiles("O=C(O)C(O)C(O)C(=O)O")
    assert not cip_pairs(unspecified) and Chem.MolToInchiKey(unspecified) not in {
        value[-1] for value in RECORDS.values()
    }
    return models


def observe(population, model_features):
    return tuple(sum(p*value for p, value in zip(population, column))
                 for column in zip(*model_features))


def recover(r_fraction, like_fraction):
    meso = 1-like_fraction
    rr = r_fraction-Fraction(meso, 2)
    return rr, like_fraction-rr, meso


def check_populations(models):
    measured = {k: features(tuple(label for _, label in cip_pairs(m))) for k, m in models.items()}
    assert measured["RS"] == measured["SR"]
    basis = tuple(measured[key] for key in ("RR", "SS", "RS"))
    half = Fraction(1, 2)
    meso = observe((0, 0, 1), basis)
    racemate = observe((half, half, 0), basis)
    assert meso == (half, 0) and racemate == (half, 1)
    assert observe((1, 0, 0), basis) == (1, 1) and observe((0, 1, 0), basis) == (0, 1)
    seen = set()
    for i in range(21):
        for j in range(21-i):
            population = tuple(Fraction(n, 20) for n in (i, j, 20-i-j))
            observed = observe(population, basis)
            assert recover(*observed) == population
            seen.add(observed)
    assert len(seen) == 231
    print("231 rational populations recovered exactly; (R fraction, like fraction) "
          "is (1/2, 0) for pure meso and (1/2, 1) for equimolar RR/SS.")


def export(models):
    EXPORT.mkdir(parents=True, exist_ok=True)
    with (EXPORT / "structures.tsv").open("w", newline="") as stream, \
            Chem.SDWriter(str(EXPORT / "structures.sdf")) as sdf:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("Configuration", "PubChem CID", "Standard InChIKey", "SMILES",
                         "R fraction", "Like fraction"))
        for word in ("RR", "SS", "RS"):
            mol = models[word]
            _, _, cid, key = RECORDS[word]
            name = "meso" if word == "RS" else word
            mol.SetProp("_Name", f"{name}-tartaric acid")
            mol.SetProp("PubChem_CID", str(cid))
            sdf.write(mol)
            writer.writerow((name, cid, key, Chem.MolToSmiles(mol), *features(word)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true")
    args = parser.parse_args()
    models = check_molecules()
    print(f"RDKit {rdBase.rdkitVersion}: RR, SS, RS and SR reproduce three PubChem identities.")
    check_populations(models)
    if args.export:
        export(models)
