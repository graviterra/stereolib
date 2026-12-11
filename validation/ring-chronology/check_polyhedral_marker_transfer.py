"""Test carbon-13/deuterium transfer on two fully configured nonprismatic CH cages."""
import argparse
from hashlib import sha256
from itertools import combinations
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

from check_cage_isotope_activation import cage
from check_hanson_duplicate_history import JAR_SHA256, read_labels
from check_mirror_cage_priority import full_word
from alkene_occurrence_priority import retained_tree
from alkene_rule1a_reporter import ReporterLimit
from isotope_priority_key import priority_keys


def tetrahedral_cage(cut):
    """Keep a tetrahedron, or truncate its first two corners at one third."""
    corners = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    sites = []
    for i in range(4):
        if i < cut:
            sites.extend((i, j) for j in range(4) if j != i)
        else:
            sites.append((i, i))
    points = [tuple((2*a+b)/3 for a, b in zip(corners[i], corners[j])) for i, j in sites]
    # Each old edge connects its surviving endpoints and each truncated
    # corner adds the three edges of its new triangular face.
    edges = [(sites.index((i, j if i < cut else i)), sites.index((j, i if j < cut else j)))
             for i, j in combinations(range(4), 2)]
    edges.extend((i, j) for i, j in combinations(range(len(sites)), 2) if sites[i][0] == sites[j][0])
    return cage(points, edges)[1]


def model(base, mask, hydrogen):
    mol = Chem.Mol(base)
    for atom in mol.GetAtoms():
        if atom.GetAtomicNum() == 6 and (mask >> atom.GetIdx()) & 1:
            if hydrogen:
                leaf, = (a for a in atom.GetNeighbors() if a.GetAtomicNum() == 1)
                leaf.SetIsotope(2)
            else:
                atom.SetIsotope(13)
    return mol


def retained_comparisons(mol, root):
    atoms = list(mol.GetAtoms())
    z = [a.GetAtomicNum() for a in atoms]
    adj = [[n.GetIdx() for n in a.GetNeighbors()] for a in atoms]
    # Within each element, the marked isotope is heavier than unspecified.
    mass = [int(a.GetIsotope() != 0) for a in atoms]
    physical, tree, genuine, origin, weight, _, _ = retained_tree(
        root, z, adj, {}, mass, {}, 100_000, ReporterLimit)
    for node, neighbors in enumerate(tree):
        if not genuine[node] or z[physical[node]] != 6:
            continue
        branches = [(node, w) for w in neighbors]
        keys = priority_keys(
            branches, lambda e: ((e[1], w) for w in tree[e[1]] if w != e[0]),
            lambda e: (z[physical[e[1]]], origin[e[1]], weight[e[1]]))
        yield tuple((a > b) - (a < b) for a, b in combinations(keys, 2))


def check(sdf, jar):
    expected = {}
    occurrence_count = 0
    carbon_readings = 0
    with Chem.SDWriter(str(sdf)) as writer:
        for cut, anchor in ((0, "-rrr"), (2, "rSRrRSRS")):
            base = tetrahedral_cage(cut)
            n = base.GetNumAtoms() // 2
            for mask in range(1 << n):
                carbon = model(base, mask, False)
                hydrogen = model(base, mask, True)
                word = full_word(carbon, n)
                assert full_word(hydrogen, n) == word, (cut, mask, word)
                if mask == 1:
                    assert word == anchor, (cut, word)
                # Re-root every genuine carbon occurrence in these selected
                # mono- and double-mark examples, including the backward edge.
                if mask == 1 or (cut == 2 and mask == (1 << 1 | 1 << 7)):
                    for root in range(n):
                        lhs = list(retained_comparisons(carbon, root))
                        assert lhs == list(retained_comparisons(hydrogen, root)), (cut, mask, root)
                        occurrence_count += len(lhs)
                for label, mol in (("13C", carbon), ("D", hydrogen)):
                    name = f"cut{cut}-mask{mask}-{label}"
                    mol.SetProp("_Name", name)
                    writer.write(mol)
                    expected[name] = " ".join(f"{i}{c}" for i, c in enumerate(word, 1) if c != "-")
                    carbon_readings += n
    assert (len(expected), carbon_readings, occurrence_count) == (544, 4224, 1752)
    if jar:
        if sha256(Path(jar).read_bytes()).hexdigest() != JAR_SHA256:
            raise ValueError("Expected the pinned Centres 1.0 release jar")
        assert read_labels(jar, sdf, len(expected)) == expected
    return len(expected), carbon_readings, occurrence_count


def main():
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise SystemExit("Use RDKit 2025.09.6 with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--structures", type=Path, help="write all explicit-H coordinate models as SDF")
    parser.add_argument("--centres-jar", default=os.environ.get("CENTRES_JAR"),
                        help="also check all models using the pinned Centres 1.0 release jar")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        records, sites, occurrences = check(args.structures or Path(tmp)/"models.sdf", args.centres_jar)
    engines = "RDKit and Centres" if args.centres_jar else "RDKit"
    print(f"{engines}: {records} models, {sites} carbon readings; "
          f"{6*occurrences} retained carrier pairs agree on {occurrences} CH occurrences.")


if __name__ == "__main__":
    main()
