"""Replay coordinate and Jmol Rule 4b comparisons on four- and eight-leaf cage trees."""

import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from threading import Thread
from zipfile import ZipFile

from rdkit import Chem
from rdkit.Chem import AllChem

from check_alkene_auxiliaries import pairing
from check_branched_reference_geometry import BINARY, SOURCES, LAUNCHER
from check_cage_tree_rankings import molecule
from check_donor_geometry import minors, volume
from check_two_ring_alkene_hands import CW, CCW


CASES = (
    ("0011", "0101", True),       # Different rooted classes, identical counts
    ("0011", "0101", False),      # Other carrier pairing of that inequivalent pair
    ("1100", "0011", True),       # Whole-child exchange
    ("0000", "0001", True),       # Different populations
    ("0000", "0001", False),      # Reverse only the alkene drawing
    ("00000011", "00010101", True),  # Nested and pooled strict orders coincide
)


def coordinates(left, right, cis, path):
    graph = Chem.AddHs(molecule(left, right, cis))
    params = AllChem.ETKDGv3()
    params.randomSeed = 321
    params.useRandomCoords = True
    params.numThreads = 1
    params.maxIterations = 8
    if AllChem.EmbedMolecule(graph, params) != 0:
        raise ValueError(f"Embedding failed for {path.name}")
    Chem.MolToMolFile(graph, str(path), includeStereo=False)
    # Check the 4-decimal coordinates in the file read by Jmol. Each tagged
    # CH(F) must lie inside its four-ray tetrahedron with the entered hand.
    written = Chem.MolFromMolFile(str(path), sanitize=False, removeHs=False)
    points = written.GetConformer().GetPositions()
    donors = set()
    for atom in graph.GetAtoms():
        if atom.GetChiralTag() in (CW, CCW):
            neighbors = [a.GetIdx() for a in atom.GetNeighbors()]
            signed = volume(points, neighbors)
            assert abs(signed) > 1 and (signed < 0) == (atom.GetChiralTag() == CW)
            assert all(x * signed > 0 for x in minors(points, atom.GetIdx(), neighbors))
            donors.add(atom.GetIdx())
    starts = [a.GetIdx() for a in graph.GetAtomWithIdx(3).GetNeighbors() if a.GetIdx() != 1]
    assert starts[0] == 4 and len(donors) == 4 * len(left)
    assert pairing(points, 1, 3, 0, 2, *starts) == cis
    return written, donors, starts


def match_positions(word):
    # Both references have two matches per cage on first arrival. After
    # sorting the histories, the second-visit matches are RR then SR (or SS
    # then RS). Only a mixed cage contributes RR/SS histories.
    n, k = len(word), word.count("0")
    return (*range(2*n), *range(4*n, 4*n+2*k), *range(6*n, 8*n-2*k))


def decode_positions(text):
    positions = []
    for field in text.split():
        endpoints = list(map(int, field.split(":")))
        positions.extend(range(endpoints[0], endpoints[-1] + 1))
    return tuple(positions)


def check_observations(section, graph, donors, starts, left, right, cis):
    points = graph.GetConformer().GetPositions()
    paths = set()
    visits = Counter()
    for hand, serial, text in re.findall(
        r"^creating aux (\S+) for [A-Z]+(\d+) = (C4-[A-Z0-9-]+)$", section, re.MULTILINE
    ):
        path = tuple(int(atom[1:]) - 1 for atom in text.split("-"))
        v = path[-1]
        assert hand in ("R", "S") and v in donors and int(serial) == v+1
        assert path not in paths and len(path) == len(set(path)) and path[1] in starts
        assert all(graph.GetBondBetweenAtoms(a, b) for a, b in zip(path, path[1:]))
        paths.add(path)
        visits[v, len(path)-1] += 1
        neighbors = graph.GetAtomWithIdx(v).GetNeighbors()
        # The donor's F, rootward carbon, other carbon, H are its four
        # carriers in descending auxiliary priority for these cage paths.
        ordered = sorted(neighbors, key=lambda a: (a.GetAtomicNum(), a.GetIdx() == path[-2]),
                         reverse=True)
        assert [a.GetAtomicNum() for a in ordered] == [9, 6, 6, 1]
        assert ordered[1].GetIdx() == path[-2]
        assert (volume(points, [a.GetIdx() for a in ordered]) < 0) == (hand == "R")
    depth = 6 + 2*(len(left).bit_length()-1)
    assert visits == Counter({(v, d): 2 for v in donors for d in (depth, depth+4)})
    scored = re.findall(r"^getBest 6 C(\d+) \(\{([^}]*)\}\)\(\{([^}]*)\}\) C4-C\1$",
                        section, re.MULTILINE)
    assert len(scored) == 2
    by_start = {int(i)-1: (r, s) for i, r, s in scored}
    scores = []
    for v, word in zip(starts, (left, right), strict=True):
        r, s = by_start[v]
        assert decode_positions(r) == decode_positions(s) == match_positions(word)
        scores.append(r)
    a, b = left.count("0"), right.count("0")
    label = "" if a == b else "Z" if (a > b) == cis else "E"
    rule = "4b" if label else ""
    return len(paths), scores, label, rule


def trace_stages(folder, java, launch):
    """Inspect the pinned binary after it has returned from both end comparisons."""
    import pexpect

    script = folder / "trace-stages.spt"
    script.write_text('load "0011-0101-cis1.mol"\ncalculate chirality {atomno=2 or atomno=4}\nquit\n')
    args = [java, "-agentlib:jdwp=transport=dt_socket,server=y,suspend=y,address=127.0.0.1:0",
            *launch, "-nos", script.name]
    with subprocess.Popen(args, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True) as target:
        try:
            address = re.fullmatch(r"Listening for transport dt_socket at address: (\d+)",
                                   target.stdout.readline().strip())
            assert address
            drain = Thread(target=target.stdout.read, daemon=True)
            drain.start()
            with pexpect.spawn(java, ["-m", "jdk.jdi/com.sun.tools.example.debug.tty.TTY",
                                     "-attach", address[1]], encoding="utf-8", timeout=45,
                               echo=False) as debugger:
                def prompt():
                    debugger.expect(r"(?:[^\n\r]*\[\d+\]|>) ")
                    return debugger.before.replace("\r", "").strip()

                prompt()
                debugger.sendline("stop at org.jmol.symmetry.CIPChirality:1149")
                prompt()
                debugger.sendline("cont")
                debugger.expect("Breakpoint hit:")
                hit = prompt()
                assert "CIPChirality.setBondChirality()" in hit
                expected = {
                    "atop": "0", "ruleA": "1", "btop": "-1", "ruleB": "10",
                    "b2.atomIndex": "3", "b2.nPriorities": "2", "b2.nRootDuplicates": "0",
                    "havePseudoAuxiliary": "false", "bsNeedRule": '"({1 2 4:8})"',
                    "b2.rule6refIndex": "-1",
                }
                with (folder / "stages.txt").open("w") as stream:
                    print("CIPChirality.setBondChirality, line 1149", file=stream)
                    for key, value in expected.items():
                        debugger.sendline("print " + key)
                        result = prompt()
                        assert result == f"{key} = {value}", result
                        print(result, file=stream)
                debugger.sendline("cont")
                debugger.expect("The application exited")
            assert target.wait(timeout=15) == 0
        finally:
            if target.poll() is None:
                target.kill()


def run(folder, jar, sources, java, debug):
    folder.mkdir(parents=True, exist_ok=True)
    for path, expected in ((jar, BINARY), (sources, SOURCES)):
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Unexpected Jmol release artifact {path}")
    launcher = folder / LAUNCHER
    launcher.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(sources) as archive:
        launcher.write_bytes(archive.read(LAUNCHER))
    launch = ["-Xmx256m", "-Djava.awt.headless=true", "-cp", str(jar.resolve()), str(launcher)]
    frames = {}
    commands = []
    for left, right, cis in CASES:
        name = f"{left}-{right}-cis{int(cis)}"
        path = folder / (name + ".mol")
        frames[name] = coordinates(left, right, cis, path)
        commands += [f'load "{path.name}"', "calculate chirality {atomno=2 or atomno=4}",
                     f'print "FOCUS {name}|" + {{atomno=2}}.chirality + "|" + '
                     '{atomno=4}.chirality + "|" + {atomno=4}.cipRule + "|"']
    script = folder / "measure.spt"
    script.write_text("\n".join([*commands, "quit", ""]))
    result = subprocess.run([java, *launch, "-nos", script.name], cwd=folder,
                            capture_output=True, text=True, timeout=120, check=True)
    log = result.stdout + result.stderr
    (folder / "jmol.log").write_text(log)
    sections = re.split(r"^FOCUS (.+)$", log, flags=re.MULTILINE)
    assert len(sections) == len(CASES)*2 + 1
    with (folder / "scores.tsv").open("w") as stream:
        out = csv.writer(stream, delimiter="\t", lineterminator="\n")
        out.writerow(("case", "atoms", "CHF_frames", "auxiliary_paths", "left_RS_match_positions",
                      "right_RS_match_positions", "bond", "rule"))
        for i, ((left, right, cis), (name, (graph, donors, starts))) in enumerate(
                zip(CASES, frames.items(), strict=True)):
            section, report = sections[2*i:2*i+2]
            paths, scores, label, rule = check_observations(section, graph, donors, starts,
                                                            left, right, cis)
            assert report == "|".join((name, label, label, rule, "")), report
            out.writerow((name, graph.GetNumAtoms(), len(donors), paths,
                          *scores, label or "-", rule or "-"))
    if debug:
        trace_stages(folder, java, launch)
    print((folder / "scores.tsv").read_text(), end="")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("folder", "jar", "sources"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--java", default="java")
    parser.add_argument("--trace-stages", action="store_true", help="Inspect tied end with JDK jdb and pexpect")
    args = parser.parse_args()
    run(args.folder.resolve(), args.jar, args.sources, args.java, args.trace_stages)
