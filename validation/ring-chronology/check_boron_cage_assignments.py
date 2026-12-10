"""Compare both Rule 4b readings of the boron cages through their last CH(F) visits."""

import argparse
import csv
from collections import defaultdict
from hashlib import sha256
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random
import re
import subprocess
import sys
from zipfile import ZipFile

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import directed_components, retained_tree
from check_alkene_auxiliaries import pairing
from check_branched_reference_geometry import BINARY, SOURCES, LAUNCHER, coordinates
from check_repeated_reference_sites import molecule
from check_two_ring_alkene_hands import stock_row
from polycyclic_alkene_priority import _compare


def donor_paths(drawing, order, full):
    """Obtain every physical path, its Rule 1 ranks, and its actual auxiliary hands."""
    mol = Chem.AddHs(drawing)
    z = [atom.GetAtomicNum() for atom in mol.GetAtoms()]
    adj = [tuple(w.GetIdx() for w in a.GetNeighbors()) for a in mol.GetAtoms()]
    partner, root = map(order.index, (1, 3))
    extras = {(root, partner): 1, (partner, root): 1}
    atoms, tree, real, marks, masses, depths, _ = retained_tree(
        root, z, adj, extras, [0] * len(z), {}, 5000, ValueError,
        core_partner=partner if full else None,
    )
    facing, _, branches, labels, origins, _ = directed_components(
        atoms, tree, marks, masses, z
    )
    carrier_ranks = _compare(labels, [0] * len(labels), branches, None, 2 * max(depths))
    prior = _compare(labels, origins, branches, None, 2 * max(depths))
    hands = {}
    auxiliary = {}
    paths = defaultdict(list)
    rank_words = defaultdict(set)
    for node, v in enumerate(atoms):
        tag = mol.GetAtomWithIdx(v).GetChiralTag()
        if not real[node] or tag == Chem.ChiralType.CHI_UNSPECIFIED:
            continue
        ports = {atoms[q]: q for q in tree[node]}
        ranks = [carrier_ranks[facing[node, ports[w]]] for w in adj[v]]
        assert len(set(ranks)) == 4
        ordered = sorted(adj[v], key=lambda w: ranks[adj[v].index(w)], reverse=True)
        assert [z[w] for w in ordered] == [9, 6, 6, 1]
        assert ordered[1] == atoms[tree[node][0]]
        odd = sum(a < b for a, b in combinations(ranks, 2)) % 2
        hands[node] = (tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW) != odd
        chain = [node]
        while tree[chain[-1]][0] != 0:
            chain.append(tree[chain[-1]][0])
        chain.reverse()
        path = (root, *(atoms[q] for q in chain))
        auxiliary[path] = "R" if hands[node] else "S"
        entry, rail = (order[atoms[q]] for q in chain[:2])
        rank_words[len(chain)].add(tuple(prior[facing[tree[q][0], q]] for q in chain))
        paths[entry].append((rail, chain))

    # Each unsigned path word is shared by all four arrivals in both cages.
    assert set(rank_words) == {5, 9} and all(len(s) == 1 for s in rank_words.values())
    histories = {}
    for entry, rows in paths.items():
        rails = defaultdict(list)
        for rail, chain in rows:
            if len(chain) == 9:
                prefix = chain[:5]
                assert (rail, prefix) in rows
                assert atoms[prefix[-1]] != atoms[chain[-1]]
                rails[rail].append((hands[prefix[-1]], hands[chain[-1]]))
        assert len(rows) == 8 and sorted(map(len, rails.values())) == [2, 2]
        histories[entry] = tuple(rails.values())
    return [histories[entry] for entry in (4, 17)], auxiliary


def readings(rails, ref):
    # There are just two rail groups, each with two paths. Every path visits
    # one donor in sphere 5 and continues uniquely to the other in sphere 9.
    groups = []
    for rail in rails:
        pairs = sorted(((a == ref, b == ref) for a, b in rail), reverse=True)
        groups.append(tuple(zip(*pairs, strict=True)))
    groups.sort(reverse=True)
    grouped = tuple(tuple(bit for rail in groups for bit in rail[col]) for col in (0, 1))
    pooled_paths = sorted(
        ((a == ref, b == ref) for rail in rails for a, b in rail), reverse=True
    )
    pooled = tuple(zip(*pooled_paths, strict=True))
    return [tuple("".join("1" if bit else "0" for bit in col) for col in word)
            for word in (grouped, pooled)]


def check_balanced_paths():
    # Both marginal populations are balanced, so RR=SS=k and RS=SR=m-k.
    for m in range(1, 17):
        previous = None
        for k in range(m + 1):
            pairs = ([(True, True), (False, False)] * k
                     + [(True, False), (False, True)] * (m - k))
            for ref in (True, False):
                ordered = sorted(((a == ref, b == ref) for a, b in pairs), reverse=True)
                first, second = ("".join(str(int(b)) for b in column)
                                 for column in zip(*ordered, strict=True))
                assert first == "1" * m + "0" * m
                assert second == "1" * k + "0" * (m-k) + "1" * (m-k) + "0" * k
            if previous is not None:
                assert second > previous
            previous = second


def check(output, classpath):
    check_balanced_paths()
    frames = StringIO()
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("left", "right", "cis", "shuffle", "core",
                         "grouped_left_5_9", "grouped_right_5_9", "grouped_bond",
                         "pooled_left_5_9", "pooled_right_5_9", "pooled_bond", "RDKit_bond"))
        words = list(product((False, True), repeat=2))
        for left, right, cis, shuffle in product(words, words, (False, True), (False, True)):
            mol = molecule(((left,), (right,)), cis)
            order = list(range(mol.GetNumAtoms()))
            if shuffle:
                Random(5305).shuffle(order)
            draw = Chem.RenumberAtoms(mol, order)
            axis = tuple(map(order.index, (1, 3)))
            oracle = Chem.Mol(draw)
            rdCIPLabeler.AssignCIPLabels(oracle)
            bond = oracle.GetBondBetweenAtoms(*axis)
            rdkit = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else "-"
            tag_words = ["".join(str(int(bit)) for bit in pair) for pair in (left, right)]
            for full in (False, True):
                history, _ = donor_paths(draw, order, full)
                results = [readings(cage, True) for cage in history]
                assert results == [readings(cage, False) for cage in history]
                for tags, result in zip((left, right), results, strict=True):
                    homogeneous = tags[0] != tags[1]
                    assert result == ([("1100", "0011"), ("1100", "0011")] if homogeneous
                                      else [("1010", "1010"), ("1100", "1100")])
                observed = []
                for a, b in zip(*results, strict=True):
                    label = "-" if a == b else "Z" if (a > b) == cis else "E"
                    observed.extend(("|".join(a), "|".join(b), label))
                assert rdkit == observed[2]
                writer.writerow((*tag_words, cis, shuffle, "full" if full else "suppressed",
                                 *observed, rdkit))
            stock_row(frames, "-".join((*tag_words, str(cis), str(shuffle))), draw, axis, rdkit)
    output.with_suffix(".stock-input.tsv").write_text(frames.getvalue())
    if classpath:
        subprocess.run(["java", "-cp", classpath, "MixedRingOrderOracle"],
                       input=frames.getvalue(), text=True, check=True)
    print(f"128 retained-tree readings, 64 RDKit {rdBase.rdkitVersion} bond checks.")


def check_coordinates(folder, jar, sources, java, classpath):
    """Feed the same rounded 3D structures to the three software readers."""
    for artifact, digest in ((jar, BINARY), (sources, SOURCES)):
        if sha256(artifact.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Jmol 14.29.17 release hash differs for {artifact}")
    launcher = folder / LAUNCHER
    launcher.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(sources) as archive:
        launcher.write_bytes(archive.read(LAUNCHER))

    commands = []
    expected = []
    frames = StringIO()
    for swap, invert, cis in product((False, True), repeat=3):
        words = [(invert, invert), (invert, not invert)]
        if swap:
            words.reverse()
        graph = molecule(tuple((w,) for w in words), cis)
        name = f"cage-{int(swap)}-{int(invert)}-{int(cis)}"
        path = folder / (name + ".mol")
        # This checks the four signed volumes and the entered Cl/entry pairing
        # after the coordinates have been rounded for the external file.
        coordinates(graph, (1, 3), cis, path)
        mol = Chem.MolFromMolFile(str(path), removeHs=False)
        Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
        # The 3D stereo finder can omit this alkene. Supply the measured
        # carrier relation to the frame-based readers, just as for the 2D panel.
        axis = mol.GetBondBetweenAtoms(1, 3)
        together = pairing(mol.GetConformer().GetPositions(), 1, 3, 0, 2, 4, 17)
        assert together == cis
        axis.SetStereoAtoms(0, 4)
        axis.SetStereo(Chem.BondStereo.STEREOCIS if together else Chem.BondStereo.STEREOTRANS)
        rdCIPLabeler.AssignCIPLabels(mol)
        rdkit = mol.GetBondBetweenAtoms(1, 3).GetProp("_CIPCode")
        jmol = "Z" if cis != swap else "E"
        assert rdkit == ("E" if jmol == "Z" else "Z")
        stock_row(frames, name, mol, (1, 3), rdkit)
        _, aux = donor_paths(graph, list(range(graph.GetNumAtoms())), True)
        assert len(aux) == 16
        scores = ["0 1 4 5", "0 1 6 7"]
        if swap:
            scores.reverse()
        local = "".join(mol.GetAtomWithIdx(i).GetProp("_CIPCode") for i in (8, 14, 21, 27))
        assert local == ("rrss" if swap else "ssrr")
        expected.append((name, jmol, local, scores, aux))
        commands.extend((
            f'load "{path.name}"', "calculate chirality",
            f'print "FOCUS {name} " + {{atomno=2}}.chirality + " " + {{atomno=4}}.chirality + '
            '" " + {atomno=4}.cipRule + " " + {atomno=9}.chirality + {atomno=15}.chirality + '
            '{atomno=22}.chirality + {atomno=28}.chirality',
        ))
    script = folder / "measure.spt"
    script.write_text("\n".join([*commands, "quit", ""]))
    result = subprocess.run(
        [java, "-Xmx256m", "-Djava.awt.headless=true", "-cp", str(jar.resolve()),
         str(launcher.resolve()), "-nos", str(script.resolve())],
        cwd=folder, text=True, capture_output=True, timeout=90, check=True,
    )
    (folder / "jmol.log").write_text(result.stdout)
    sections = re.split(r"^FOCUS (.+)$", result.stdout, flags=re.MULTILINE)
    assert len(sections) == 2 * len(expected) + 1
    for i, (name, label, local, scores, aux) in enumerate(expected):
        section, report = sections[2*i:2*i+2]
        assert report == f"{name} {label} {label} 4b {local}"
        score_rows = re.findall(r"^getBest 6 B(5|18) \(\{([^}]*)\}\)\(\{([^}]*)\}\) C4-B\1$",
                                section, flags=re.MULTILINE)
        assert score_rows == [(v, s, s) for v, s in zip(("5", "18"), scores, strict=True)]
        paths = {}
        for hand, route in re.findall(r"^creating aux ([RS]) for C\d+ = (C4-B(?:5|18)-[BC0-9-]+)$",
                                      section, flags=re.MULTILINE):
            route = tuple(int(atom[1:]) - 1 for atom in route.split("-"))
            assert route not in paths
            paths[route] = hand
        assert paths == aux
    (folder / "coordinates.stock-input.tsv").write_text(frames.getvalue())
    if classpath:
        subprocess.run(["java", "-cp", classpath, "MixedRingOrderOracle"],
                       input=frames.getvalue(), text=True, check=True)
    print("8 coordinate models, 128 Jmol auxiliary paths and both score words per cage checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--classpath", help="Stock Centres jar and compiled MixedRingOrderOracle")
    parser.add_argument("--jmol", nargs=2, type=Path, metavar=("JAR", "SOURCES"),
                        help="Check the eight coordinate models with pinned Jmol 14.29.17")
    parser.add_argument("--java", default="java", help="JDK 17+ for the Jmol data launcher")
    args = parser.parse_args()
    check(args.output, args.classpath)
    if args.jmol:
        check_coordinates(args.output.with_suffix(".coordinates"), *args.jmol, args.java, args.classpath)
