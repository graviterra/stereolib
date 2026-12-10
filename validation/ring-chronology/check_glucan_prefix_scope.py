"""Replay nested substituent names against whole-molecule C1 priority and local parity."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from check_glucan_external_records import DATA, local, neigh, rooted_sites, sugar_rings
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

OPSIN = "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45"
RING = ((8, 6, 1), (8, 1, 1))
LINK = {2: ((8, 8, 1), (8, 6, 1)), 3: ((8, 6, 1), (8, 6, 1))}
PREFIX = (
    "(2X,3S,4S,5S,6R)-4,5-dihydroxy-6-(hydroxymethyl)-3-"
    "[(2R,3S,4S,5S,6R)-3,4,5-trihydroxy-6-(hydroxymethyl)oxan-2-yl]oxyoxan-2-yl"
)


def canonical(s):
    return Chem.MolToSmiles(Chem.MolFromSmiles(s))


def path_rows(m):
    rows = sugar_rings(m)
    lookup = {a: (r, j) for r, row in enumerate(rows) for j, a in enumerate(row)}
    edges = {}
    for i, row in enumerate(rows):
        (oxygen,) = set(neigh(m, row[1])) - set(row[:6])
        other = set(neigh(m, oxygen)) - {row[1]}
        if other:
            (parent_atom,) = other
            edges[i] = lookup[parent_atom]
    indices = {}
    for i, row in enumerate(rows):
        path = []
        k = i
        seen = set()
        while k in edges:
            assert k not in seen
            seen.add(k)
            k, slot = edges[k]
            path.append(slot)
        key = tuple(reversed(path))
        assert key not in indices
        indices[key] = row
    return indices


def sphere_four(m, c1, oxygen):
    """Specific neutral, single-bonded C1-O-C-CH(H) branches in the matched mannose motifs."""
    (center,) = set(neigh(m, oxygen)) - {c1}
    assert m.GetAtomWithIdx(oxygen).GetAtomicNum() == 8
    assert m.GetAtomWithIdx(center).GetAtomicNum() == 6

    def children(vertex, parent):
        a = m.GetAtomWithIdx(vertex)
        return tuple(
            sorted(
                [x.GetAtomicNum() for x in a.GetNeighbors() if x.GetIdx() != parent]
                + [1] * a.GetTotalNumHs(),
                reverse=True,
            )
        )

    assert children(center, oxygen) == (6, 6, 1)
    return tuple(
        sorted(
            [children(i, center) for i in neigh(m, center) if i != oxygen], reverse=True
        )
    )


def motif(m, path):
    row = path_rows(m)[path]
    ring, c1 = row[:2]
    (bridge,) = set(neigh(m, c1)) - set(row[:6])
    assert sphere_four(m, c1, ring) == RING
    assert sphere_four(m, c1, bridge) == LINK[path[-1]] > RING
    return tuple(local(m, row, j) for j in range(1, 6))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--opsin-jar", type=Path, help="reparse the eight deposited input names"
    )
    args = parser.parse_args()
    packet = json.loads((DATA / "pubchem-prefix-scope.json").read_text())
    small = {r["CID"]: r for r in packet["pubchem"]}

    def struct(rows):
        return {
            r["CID"]: r
            for r in json.loads((DATA / rows).read_text())["PropertyTable"][
                "Properties"
            ]
        }

    large = struct("pubchem-external-controls.json")
    names = struct("pubchem-external-names.json")
    cases = [(25194049, (2,), (4, 4, 3, 2)), (91858407, (3,), (4, 4, 6, 3))]
    for cid, short, long in cases:
        s = small[cid]
        assert PREFIX.replace("X", "R") in s["IUPACName"]
        m = Chem.MolFromSmiles(s["SMILES"])
        tested = (11400707,) if short == (2,) else (11400707, 71297330, 71297337)
        for big in tested:
            q = Chem.MolFromSmiles(large[big]["SMILES"])
            assert PREFIX.replace("X", "S") in names[big]["IUPACName"]
            assert motif(m, short) == motif(q, long)
            assert rooted_sites(m)[short, 1] == rooted_sites(q)[long, 1] == (1, "R")
            # The child entering the disputed middle donor is also indexed at its O2.
            assert short + (2,) in path_rows(m) and long + (2,) in path_rows(q)
    for s in small.values():
        assert canonical(s["SMILES"]) == canonical(s["opsin_2_10_smi"])
        assert Chem.MolToInchiKey(Chem.MolFromSmiles(s["SMILES"])) == s["InChIKey"]
    assert rooted_sites(Chem.MolFromSmiles(small[439512]["SMILES"]))[(3,), 1] == (
        1,
        "R",
    )
    assert rooted_sites(Chem.MolFromSmiles(small[439193]["SMILES"]))[(6,), 1] == (
        1,
        "S",
    )
    synthetic = packet["synthetic"]
    mols = [Chem.MolFromSmiles(s["opsin_2_10_smi"]) for s in synthetic]
    assert [Chem.MolToSmiles(m) for m in mols[:2]] == [
        Chem.MolToSmiles(m) for m in mols[2:]
    ]
    signs = []
    for m in mols[:2]:
        rdCIPLabeler.AssignCIPLabels(m)
        (c,) = [a for a in m.GetAtoms() if a.HasProp("_CIPCode")]
        assert c.GetProp("_CIPCode") == "R"
        (ring_o,) = [
            a for a in c.GetNeighbors() if a.GetAtomicNum() == 8 and a.IsInRing()
        ]
        (ring_c,) = [
            a for a in c.GetNeighbors() if a.GetAtomicNum() == 6 and a.IsInRing()
        ]
        signs.append(local(m, (ring_o.GetIdx(), c.GetIdx(), ring_c.GetIdx()), 1))
    assert signs[0] == -signs[1]
    if args.opsin_jar:
        assert hashlib.sha256(args.opsin_jar.read_bytes()).hexdigest() == OPSIN
        strings = [s["IUPACName"] for s in small.values()] + [
            s["name"] for s in synthetic
        ]
        run = subprocess.run(
            ["java", "-Xmx128m", "-jar", str(args.opsin_jar), "-osmi"],
            input="\n".join(strings) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        assert run.stdout.splitlines() == [
            s["opsin_2_10_smi"] for s in [*small.values(), *synthetic]
        ]
    print(
        "Four PubChem controls round-trip. Four affected C1 sites match the R trimannose controls through sphere four. Prefix/parent oxane controls agree."
    )


if __name__ == "__main__":
    main()
