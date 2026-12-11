"""Check staged C/C priorities after transferring carbon isotope marks to attached H.

Each in-domain carbon has at most three carbon neighbours. A selected carbon
is 13C in the first structure; every H on that carbon is D in the second.
Physical atom and port indices are zero-based. Two separate framed controls
test sharp reversals at a three-child row and at a three-mass row. --structures
writes those four boundary isotopologues. --centres-jar independently checks
their full assignments and their ordered carriers against the pinned release.
"""
import argparse
import csv
from hashlib import sha256
from itertools import combinations, product
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem import AllChem, rdDepictor

from check_cage_isotope_activation import cage, prism
from check_hanson_duplicate_history import JAR_SHA256, read_labels
from check_mirror_cage_priority import full_word
from centres_isotope_order import compare_many
from fresh_isotope_priority import compare_carriers
from isotope_priority_key import carrier_keys, first_difference
from pendant_isotope_priority import PendantPriority


FIELDS = ("category", "backbone", "carbon_mass_marks", "original_path", "port_a", "port_b",
          "carbon_sign", "hydrogen_sign", "carbon_rule", "hydrogen_rule", "carbon_word",
          "hydrogen_word")
RULE = {None: "tie", 0: "1a", 1: "1b", 2: "2"}


def isotope_pair(base, masses):
    carbon, hydrogen = Chem.Mol(base), Chem.Mol(base)
    for v, mass in masses.items():
        carbon.GetAtomWithIdx(v).SetIsotope(mass)
        leaves = [a for a in hydrogen.GetAtomWithIdx(v).GetNeighbors() if a.GetAtomicNum() == 1]
        assert leaves
        for a in leaves:
            a.SetIsotope(mass - 11)
    return carbon, hydrogen


def petersen():
    graph = Chem.RWMol()
    for _ in range(10):
        graph.AddAtom(Chem.Atom(6))
    for i in range(5):
        for u, v in ((i, (i+1) % 5), (i, 5+i), (5+i, 5+(i+2) % 5)):
            graph.AddBond(u, v, Chem.BondType.SINGLE)
    m = graph.GetMol()
    Chem.SanitizeMol(m)
    return Chem.AddHs(m)


def sample():
    for name, smiles in (
        ("pentane", "CCCCC"), ("cyclohexane", "C1CCCCC1"),
        ("methylcyclopentane", "CC1CCCC1"), ("decalin", "C1CCC2CCCCC2C1"),
        ("norbornane", "C1CC2CCC1C2"), ("tetrahedrane", "C12C3C1C23"),
    ):
        yield name, Chem.AddHs(Chem.MolFromSmiles(smiles))
    yield "Petersen", petersen()


def carbon_ports(m, v):
    return sorted(a.GetIdx() for a in m.GetAtomWithIdx(v).GetNeighbors() if a.GetAtomicNum() == 6)


def marks_label(marks):
    return ",".join(f"{v}:{m}" for v, m in sorted(marks.items())) or "-"


def backbone_rows():
    for name, base in sample():
        n = sum(a.GetAtomicNum() == 6 for a in base.GetAtoms())
        assert all(1 <= len(carbon_ports(base, v)) <= 3 for v in range(n))
        patterns = ((), (0,), (n-1,), (0, n//2), tuple(range(0, n, 2)), tuple(range(n)))
        for sites in dict.fromkeys(patterns):
            marks = dict.fromkeys(sites, 13)
            carbon, hydrogen = isotope_pair(base, marks)
            for root in range(n):
                ctree = PendantPriority(carbon, root, zero_duplicate_mass=True)
                htree = PendantPriority(hydrogen, root, zero_duplicate_mass=True)
                paths = [(root,)]
                # At two different original roots, use every carbon entry and
                # one two-edge path below each (including the parent-facing port).
                if root in (0, n//2):
                    for a in carbon_ports(base, root):
                        paths.append((root, a))
                        next_ports = [b for b in carbon_ports(base, a) if b != root]
                        if next_ports:
                            paths.append((root, a, next_ports[0]))
                for path in paths:
                    ckeys, hkeys = ctree.carrier_keys(path), htree.carrier_keys(path)
                    ports = carbon_ports(base, path[-1])
                    if len(path) == 1 and len(ports) >= 2:
                        # The independent fresh-root path generator keeps every
                        # terminal occurrence and both uncompressed FIFO rows.
                        ci = dict(zip(ports, carrier_keys(carbon, root, ports, policy="zero"), strict=True))
                        hi = dict(zip(ports, carrier_keys(hydrogen, root, ports, policy="zero"), strict=True))
                    for a, b in combinations(ports, 2):
                        cs, cr = first_difference(ckeys[a], ckeys[b])
                        hs, hr = first_difference(hkeys[a], hkeys[b])
                        assert (cs, cr) == (hs, hr), (name, sites, path, a, b)
                        if len(path) == 1:
                            assert first_difference(ci[a], ci[b]) == (cs, cr)
                            assert first_difference(hi[a], hi[b]) == (hs, hr)
                        yield ("fresh" if len(path) == 1 else "retained", name, marks_label(marks),
                               ",".join(map(str, path)), a, b, cs, hs, RULE[cr], RULE[hr], "", "")


def check_cycle_alphabet():
    base = Chem.AddHs(Chem.MolFromSmiles("C1CCCC1"))
    # By rotation every focus is represented among the words about carbon 0.
    for word in product((0, 13, 14), repeat=5):
        marks = {i: rank for i, rank in enumerate(word) if rank}
        carbon, hydrogen = isotope_pair(base, marks)
        a, b = (compare_carriers(m, 0, (1, 4), zero_duplicate_mass=True)
                for m in (carbon, hydrogen))
        assert (a.sign, a.rule) == (b.sign, b.rule), word
        if a.sign:
            assert a.rule == "2" and b.first.sphere == a.first.sphere + 1, word


def boundary_cases():
    q = Chem.AddHs(Chem.MolFromSmiles("CC(C(C1CC1)(C)C)C(C1CC1)(C)C"))
    assert AllChem.EmbedMolecule(q, randomSeed=7421) == 0
    Chem.AssignAtomChiralTagsFromStructure(q)
    for a in q.GetAtoms():
        if a.GetIdx() != 1:
            a.SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    # A wedged 2D export preserves the one specified frame while avoiding
    # unintended 3D frame inference on other unconfigured atoms on SDF intake.
    rdDepictor.Compute2DCoords(q)
    yield ("three-children", q, 1, (2, 8), {3: 13, 12: 13, 13: 13},
           (-1, 1), ("-R------------", "-S------------"))
    yield ("three-masses", cage(*prism(5))[1], 0, (4, 1), {2: 13, 9: 14},
           (1, -1), ("RSSRRSSRRS", "SSSRRSSRRS"))


def boundary_rows(sdf, jar):
    expected, cases, signs = {}, [], []
    rows = []
    with Chem.SDWriter(str(sdf)) as out:
        for name, base, root, ports, marks, want, words in boundary_cases():
            for i, m in enumerate(isotope_pair(base, marks)):
                for zero in (False, True):
                    r = compare_carriers(m, root, ports, zero_duplicate_mass=zero)
                    assert (r.sign, r.rule) == (want[i], "2"), (name, i, zero, r)
                word = full_word(m, sum(a.GetAtomicNum() == 6 for a in m.GetAtoms()))
                assert word == words[i], (name, i, word)
                key = name + ("-carbon" if i == 0 else "-hydrogen")
                m.SetProp("_Name", key)
                m.SetProp("ORDERED_PORTS_ZERO_BASED", ",".join(map(str, ports)))
                m.SetProp("FOCUS_ZERO_BASED", str(root))
                m.SetProp("RULE_2_SIGN", str(want[i]))
                m.SetProp("RDKIT_CARBON_WORD", word)
                out.write(m)
                expected[key] = " ".join(f"{a}{d}" for a, d in enumerate(word, 1) if d != "-")
                cases.append((m, root, ports))
                signs.append(want[i])
            rows.append(("boundary", name, marks_label(marks), str(root), *ports, *want,
                         "2", "2", *words))
    if jar:
        assert sha256(Path(jar).read_bytes()).hexdigest() == JAR_SHA256
        assert read_labels(str(jar), sdf, len(expected)) == expected
        for order, sign in zip(compare_many(cases, centres_jar=jar), signs, strict=True):
            assert (order.before, order.after) == (0, sign)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--structures", type=Path)
    parser.add_argument("--centres-jar", type=Path, default=os.environ.get("CENTRES_JAR"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    check_cycle_alphabet()
    print("243 three-rank cyclopentane words preserve priority and delay each strict decision by one sphere.")
    with TemporaryDirectory() as temp:
        rows = list(backbone_rows())
        rows.extend(boundary_rows(args.structures or Path(temp) / "boundaries.sdf", args.centres_jar))
    if args.output:
        with args.output.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(FIELDS)
            writer.writerows(rows)
    for kind in ("fresh", "retained", "boundary"):
        group = [r for r in rows if r[0] == kind]
        print(f"{kind}: {len(group)} port pairs, {sum(r[6] == 0 for r in group)} ties")
    print("Four configured boundary structures and their ordered signs verified.")


if __name__ == "__main__":
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise SystemExit("Use RDKit 2025.09.6 with assertions enabled")
    main()
