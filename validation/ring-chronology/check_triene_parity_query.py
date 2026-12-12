#!/usr/bin/env python3
"""Round-trip one native RDKit molecular query for projected triene E/Z parity.

Use --write-query FILE to save the JSON, or --read-query FILE to test an
existing record. On complete candidates a single stereo-aware substructure
match tests membership. On partial candidates this query requires all three
sites to be specified. Its domain is the unsubstituted cyclododecatriene.
"""
import argparse
import itertools
import json
import random
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


EVEN = {"ZZZ", "ZEE", "EZE", "EEZ"}
OPS = Chem.CompositeQueryType


def ring_text(word):
    # From the root methylene go first to the neighbouring vinyl carbon.
    cores = {"E": "/C=C/C", "Z": "/C=C\\C", "?": "C=CC"}
    return "C1" + "C".join(cores[letter] for letter in word) + "1"


def site_predicate(position, letter):
    word = ["?", "?", "?"]
    word[position] = letter
    holder = Chem.MolFromSmarts("*")
    # Parse the stereochemical predicate as a top-level query, preserving
    # the cis/trans bond and stereoAtoms before making it recursive.
    Chem.AddRecursiveQuery(holder, Chem.MolFromSmarts(ring_text(word)), 0, False)
    return holder


def combine(left, right, operation):
    left.GetAtomWithIdx(0).ExpandQuery(right.GetAtomWithIdx(0), operation)


def make_query():
    scaffold = Chem.MolFromSmarts(ring_text("???"))
    for atom in scaffold.GetAtoms():
        hydrogens = 1 if atom.GetIdx() % 4 in (1, 2) else 2
        atom.ExpandQuery(Chem.AtomFromSmarts(f"[D2H{hydrogens}+0]"), OPS.COMPOSITE_AND)
    # An even number of E's is an odd number of Z's on three axes.
    odd_z = site_predicate(0, "Z")
    for i in (1, 2):
        combine(odd_z, site_predicate(i, "Z"), OPS.COMPOSITE_XOR)
    combine(scaffold, odd_z, OPS.COMPOSITE_AND)
    for i in range(3):
        specified = site_predicate(i, "E")
        combine(specified, site_predicate(i, "Z"), OPS.COMPOSITE_OR)
        combine(scaffold, specified, OPS.COMPOSITE_AND)
    return scaffold


def indexed_word(mol, original_indices):
    rdCIPLabeler.AssignCIPLabels(mol)
    letters = {}
    for bond in mol.GetBonds():
        if bond.GetBondType() == Chem.BondType.DOUBLE:
            position = min(original_indices[bond.GetBeginAtomIdx()], original_indices[bond.GetEndAtomIdx()])
            letters[position] = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else "?"
    return "".join(letters[key] for key in sorted(letters))


def candidate(word):
    mol = Chem.MolFromSmiles(ring_text(word))
    assert indexed_word(mol, range(12)) == word
    return mol


def shuffled_smiles(mol, rng):
    order = list(range(12))
    rng.shuffle(order)
    shuffled = Chem.RenumberAtoms(mol, order)
    # Starting at CH2 keeps the ring-closure digit off a double bond.
    saturated = [atom.GetIdx() for atom in shuffled.GetAtoms() if atom.GetTotalNumHs() == 2]
    text = Chem.MolToSmiles(shuffled, canonical=False, rootedAtAtom=rng.choice(saturated))
    output_order = json.loads(shuffled.GetProp("_smilesAtomOutputOrder"))
    return Chem.MolFromSmiles(text), [order[index] for index in output_order]


def verify(record):
    (query,) = Chem.JSONToMols(record)
    assert (query.GetNumAtoms(), query.GetNumBonds()) == (12, 12)
    assert query.GetAtomWithIdx(0).DescribeQuery().count("AtomXor") == 2
    local_z = [site_predicate(i, "Z") for i in range(3)]
    matches = set()
    rng = random.Random(561)
    random_tests = 0
    writer_changes = 0
    for i, letters in enumerate(itertools.product("EZ?", repeat=3)):
        word = "".join(letters)
        mol = candidate(word)
        # At the indexed root, each predicate reads its own named axis.
        # Only one traversal goes from that methylene first to a vinyl carbon.
        for j, site in enumerate(local_z):
            roots = mol.GetSubstructMatches(site, useChirality=True)
            assert ((0,) in roots) == (word[j] == "Z")
        expected = word in EVEN
        result = mol.HasSubstructMatch(query, useChirality=True)
        if result:
            matches.add(word)
        assert result == expected, (word, expected, result)
        for _ in range(32):
            parsed, indices = shuffled_smiles(mol, rng)
            assert indexed_word(parsed, indices) == word
            assert parsed.HasSubstructMatch(query, useChirality=True) == expected
        for text in Chem.MolToRandomSmilesVect(mol, 32, randomSeed=561 + i):
            parsed = Chem.MolFromSmiles(text)
            read_word = indexed_word(parsed, range(12))
            writer_changes += sorted(read_word) != sorted(word)
            assert parsed.HasSubstructMatch(query, useChirality=True) == (read_word in EVEN), (word, text)
            random_tests += 1
    assert matches == EVEN
    all_z = ring_text("ZZZ")
    methylated = all_z.replace("C1", "C1(C)", 1)
    fused = all_z.replace("C1", "C12", 1) + "C2"
    for smiles in ("C1CCCCCCCCCCC1", "CC=CCCC=CCCC=CC", methylated, fused):
        assert not Chem.MolFromSmiles(smiles).HasSubstructMatch(query, useChirality=True)
    # Test the tempting alternative spelling independently of the JSON.
    # On RDKit 2025.09.6 the nested SMARTS parser loses alkene stereo.
    text_or = "[" + ",".join("$(" + ring_text(w) + ")" for w in sorted(EVEN)) + "]"
    recursive = Chem.MolFromSmarts(Chem.MolToSmarts(Chem.MolFromSmarts(text_or)))
    complete = ["".join(letters) for letters in itertools.product("EZ", repeat=3)]
    smarts_hits = [w for w in complete if candidate(w).HasSubstructMatch(recursive, useChirality=True)]
    if rdBase.rdkitVersion == "2025.09.6":
        assert smarts_hits == complete
    print("RDKit", rdBase.rdkitVersion)
    print("Single rdkitjson query: matched", " ".join(sorted(matches)))
    print("Rejected all four odd words, all 19 partial inputs, and four scaffold controls.")
    print(f"Atom-shuffled, CH2-rooted SMILES: {random_tests} preserved indexed words.")
    print(f"Unrestricted random SMILES: {random_tests} matched the reread CIP result; "
          f"{writer_changes} changed the input E/Z/? counts.")
    print("Recursive SMARTS text control matched:", " ".join(smarts_hits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    files = parser.add_mutually_exclusive_group()
    files.add_argument("--write-query", type=Path)
    files.add_argument("--read-query", type=Path)
    parser.add_argument("--cdk-queries", type=Path,
                        help="check the four SMARTS texts exported by CheckTrieneSmarts.java")
    args = parser.parse_args()
    if args.read_query:
        record = args.read_query.read_text()
    else:
        record = Chem.MolToJSON(make_query())
        if args.write_query:
            args.write_query.write_text(record + "\n")
            record = args.write_query.read_text()
    assert len(json.loads(record)["molecules"]) == 1
    verify(record)
    if args.cdk_queries:
        for shape in ("path", "cyclic"):
            for stage in ("input", "generated"):
                name = f"{shape}-alternatives-{stage}.smarts"
                query = Chem.MolFromSmarts((args.cdk_queries / name).read_text().strip())
                assert query is not None
                hits = sum(candidate("".join(w)).HasSubstructMatch(query, useChirality=True)
                           for w in itertools.product("EZ?", repeat=3))
                print(f"CDK text {name} in RDKit: {hits}/27")
                if rdBase.rdkitVersion == "2025.09.6":
                    assert hits == 27


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    main()
