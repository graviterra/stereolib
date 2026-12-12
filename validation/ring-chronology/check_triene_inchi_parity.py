"""Check Standard InChI on all 27 local E/Z/? annotations of the registered triene.

Run under Python with RDKit 2025.09.6; --tsv FILE writes the 54 rows.
The experiment reads only the 1S identifier. It inspects every isomorphism to
the registered constitution, with a second run on an adjacent 13CH2 isotopologue.
Partial annotations denote all local E/Z completions for this comparison.
See https://www.inchi-trust.org/technical-faq/ for canonical numbering and AuxInfo.
"""
import argparse
import csv
from collections import defaultdict
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path

from check_triene_stereo_formats import (
    ALTERNATIVES,
    DOUBLE_STARTS,
    WORDS,
    annotated,
    expected_support,
)
from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi

SHUFFLE = (6, 2, 10, 3, 0, 8, 1, 9, 11, 7, 4, 5)
PATTERNS = tuple(map("".join, product("EZ?", repeat=3)))
EVEN = set(ALTERNATIVES)


def source(pattern, marked):
    mol = annotated(pattern)
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    if marked:
        mol.GetAtomWithIdx(0).SetIsotope(13)
    return mol


def identifier(mol, all_unknown):
    value, code, message, _, _ = rdinchi.MolToInchi(mol)
    assert value.startswith("InChI=1S/")
    if all_unknown:
        assert (code, message) in {(0, ""), (1, "Omitted undefined stereo")}
        assert "/b" not in value
    else:
        assert (code, message) == (0, "") and "/b" in value
    return value


def atom_signature(atom):
    return (atom.GetAtomicNum(), atom.GetIsotope(), atom.GetFormalCharge(),
            atom.GetTotalNumHs(), atom.GetNumRadicalElectrons(), atom.GetIsAromatic())


def registrations(mol, template):
    # Every isomorphism of a cycle chooses an image for vertex zero and one
    # of its two neighbors for vertex one. The remaining walk is forced.
    n = template.GetNumAtoms()
    assert mol.GetNumAtoms() == mol.GetNumBonds() == n
    assert all(atom.GetDegree() == 2 and not atom.GetAtomMapNum() for atom in mol.GetAtoms())
    for start in mol.GetAtoms():
        for neighbor in start.GetNeighbors():
            indices = [start.GetIdx(), neighbor.GetIdx()]
            while len(indices) < n:
                new, = (atom.GetIdx() for atom in mol.GetAtomWithIdx(indices[-1]).GetNeighbors()
                        if atom.GetIdx() != indices[-2])
                indices.append(new)
            assert len(set(indices)) == n and mol.GetBondBetweenAtoms(indices[-1], indices[0])
            if any(atom_signature(template.GetAtomWithIdx(i)) != atom_signature(mol.GetAtomWithIdx(j))
                   for i, j in enumerate(indices)):
                continue
            if all(template.GetBondBetweenAtoms(i, (i + 1) % n).GetBondType()
                   == mol.GetBondBetweenAtoms(j, indices[(i + 1) % n]).GetBondType()
                   for i, j in enumerate(indices)):
                yield indices


def read_letter(mol, order, start):
    left, right = order[start:start + 2]
    bond = mol.GetBondBetweenAtoms(left, right)
    stereo = bond.GetStereo()
    if stereo in (Chem.BondStereo.STEREOANY, Chem.BondStereo.STEREONONE):
        return "?"
    # The ring neighbors are the only heavy exterior atoms. An end reversal
    # must reverse both reference identities before we read their relative face.
    refs = (order[start - 1], order[start + 2])
    if bond.GetBeginAtomIdx() != left:
        refs = refs[::-1]
    assert tuple(bond.GetStereoAtoms()) == refs
    return {Chem.BondStereo.STEREOCIS: "Z", Chem.BondStereo.STEREOZ: "Z",
            Chem.BondStereo.STEREOTRANS: "E", Chem.BondStereo.STEREOE: "E"}[stereo]


def decoded(value, template, marked, all_unknown):
    mol, code, message, _ = rdinchi.InchiToMol(value)
    assert mol is not None and (code, message) == (0, "")
    found = None
    for reordered in (mol, Chem.RenumberAtoms(mol, SHUFFLE)):
        assert identifier(reordered, all_unknown) == value
        maps = list(registrations(reordered, template))
        assert len(maps) == (1 if marked else 6)
        patterns = {"".join(read_letter(reordered, order, start) for start in DOUBLE_STARTS)
                    for order in maps}
        if found is not None:
            assert patterns == found
        found = patterns
    return found


def check_updates(fibres, saturated, marked):
    """Can the filtered prior be computed from the set of prior identifiers?"""
    word_id = {word: value for value, fibre in fibres.items() for word in fibre}
    assert set(word_id) == set(WORDS)
    priors = [frozenset(subset) for size in range(len(WORDS) + 1)
              for subset in combinations(WORDS, size)]
    images = {prior: frozenset(word_id[word] for word in prior) for prior in priors}
    histories = defaultdict(list)
    for prior, ids in images.items():
        histories[ids].append(prior)
    # For each observed identifier, any nonempty subset of its fibre may
    # have generated it. The empty identifier set has just the empty prior.
    for ids, possible_priors in histories.items():
        assert len(possible_priors) == prod(2 ** len(fibres[value]) - 1 for value in ids)
    largest = max(map(len, histories.values()))
    even_histories = len(histories[images[frozenset(EVEN)]])
    assert (largest, even_histories) == ((1, 1) if marked else (49, 7))

    admissible = set()
    for observation in priors:
        outcomes = defaultdict(set)
        for prior in priors:
            outcomes[images[prior]].add(images[prior & observation])
        if all(len(results) == 1 for results in outcomes.values()):
            admissible.add(observation)
            assert all(results == {ids & images[observation]} for ids, results in outcomes.items())
    assert admissible == saturated and len(admissible) == (256 if marked else 16)
    site_one_e = frozenset(w for w in WORDS if w[0] == "E")
    first, second = frozenset({"EEZ"}), frozenset({"ZEE"})
    assert (images[first] == images[second]) == (not marked)
    assert images[first & site_one_e] == images[first] and not images[second & site_one_e]
    assert (site_one_e in admissible) == marked
    print(f"13C={marked}: {len(admissible)} of 256 future observations admit an identifier update "
          f"for all 256 priors; largest prior multiplicity {largest}; "
          f"priors reporting the even family's identifier set {even_histories}.")


def check(marked):
    template = source("???", marked)
    oracle = defaultdict(set)
    rows = []
    partition = {}
    for pattern in PATTERNS:
        mol = source(pattern, marked)
        value = identifier(mol, pattern == "???")
        assert identifier(Chem.RenumberAtoms(mol, SHUFFLE), pattern == "???") == value
        recovered = decoded(value, template, marked, pattern == "???")
        target = {pattern} if marked else set(map("".join, permutations(pattern)))
        assert recovered == target, (pattern, value, recovered)
        support = set().union(*(expected_support(word) for word in recovered))
        if "?" in pattern:
            assert support & EVEN and support - EVEN
        oracle[value].add(pattern)
        partition[value] = recovered
        rows.append((int(marked), pattern, value, ",".join(sorted(recovered)), ",".join(sorted(support))))
    # Compare full identifier strings both ways. The displayed words were
    # reconstructed above from bond frames and all constitutional registrations.
    assert oracle == partition
    complete = {value for value, group in oracle.items() if group <= set(WORDS)}
    even_ids = {value for value in complete if oracle[value] <= EVEN}
    odd_ids = {value for value in complete if oracle[value].isdisjoint(EVEN)}
    assert even_ids | odd_ids == complete and even_ids.isdisjoint(odd_ids)
    assert set().union(*(oracle[value] for value in even_ids)) == EVEN
    assert len(even_ids) == len(odd_ids) == (4 if marked else 2)
    # The complete identifier classes partition eight registrations. Enumerate
    # all their unions to count exactly which indexed relations can descend.
    unions = {frozenset()}
    for value in complete:
        unions |= {relation.union(oracle[value]) for relation in unions}
    assert len(unions) == (256 if marked else 16)
    assert frozenset(EVEN) in unions
    for _, _, _, _, support in rows:
        assert frozenset(support.split(",")) in unions
    assert len(oracle) == (27 if marked else 10)
    assert len(oracle) - len(complete) == (19 if marked else 6)
    print(f"13C={marked}: {len(complete)} complete identifiers, {len(even_ids)} even, "
          f"{len(odd_ids)} odd; {len(oracle) - len(complete)} partial identifiers; "
          f"{1 if marked else 6} constitutional registrations; "
          f"{len(unions)} of 256 indexed relations expressible by identifier sets.")
    check_updates({value: oracle[value] for value in complete}, unions, marked)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tsv", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Requires assertions enabled.")
    print(f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}")
    rows = check(False) + check(True)
    if args.tsv:
        with args.tsv.open("w", newline="") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerow(("marked", "input", "standard_inchi", "decoded_registrations", "complete_support"))
            writer.writerows(rows)


if __name__ == "__main__":
    main()
