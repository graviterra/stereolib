"""Compare the 36 distinct arm trims of a deposited high-mannose glycan, plus isopanose."""

import argparse
import hashlib
import json
import subprocess
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from check_glucan_external_records import local, neigh, rooted_sites, sugar_rings
from check_glucan_prefix_scope import OPSIN, canonical, path_rows
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/glycan-branch-reuse"
BASES = ((4, 4), (4, 4, 6), (4, 4, 6))
PATHS = ((4, 4, 3, 2, 2), (4, 4, 6, 3, 2), (4, 4, 6, 6, 2))


def trim(m, rows, arms):
    """Keep the specified number of residues on each of the three arms beyond the fixed core."""
    v = Chem.RWMol(m)
    for base, full, n in zip(BASES, PATHS, arms, strict=True):
        if len(base) + n < len(full):
            row = rows[full[: len(base) + n + 1]]
            c1 = row[1]
            (bridge,) = set(neigh(m, c1)) - set(row[:6])
            v.RemoveBond(c1, bridge)
    (core,) = [g for g in Chem.GetMolFrags(v) if rows[()][1] in g]
    for i in reversed(range(v.GetNumAtoms())):
        if i not in core:
            v.RemoveAtom(i)
    out = v.GetMol()
    Chem.SanitizeMol(out)
    return out


def groups(m, paths, sites):
    """Rooted, ordered donor subtrees, typed by C2 heteroatom and all ring stereocenters."""

    def branch(p):
        row = paths[p]
        (c2branch,) = set(neigh(m, row[2])) - set(row[:6])
        descendants = tuple(
            (q[-1], branch(q))
            for q in sorted(paths)
            if len(q) == len(p) + 1 and q[:-1] == p
        )
        return (
            m.GetAtomWithIdx(c2branch).GetAtomicNum(),
            tuple(sites[p, j][0] for j in range(1, 6)),
            descendants,
        )

    result = defaultdict(list)
    for p in paths:
        if p:
            result[branch(p)].append(p)
    return result.values()


def panel(reparse):
    records = json.loads((DATA / "trimmed-mannose.json").read_text())
    expected = set(product(range(4), range(3), range(3)))
    assert len(records) == len(expected) == len({r["pubchem"]["CID"] for r in records})
    assert {tuple(r["arms"]) for r in records} == expected
    (big,) = [r for r in records if r["arms"] == [3, 2, 2]]
    assert big["pubchem"]["CID"] == 11400707
    parent = Chem.MolFromSmiles(big["pubchem"]["SMILES"])
    parent_paths = path_rows(parent)
    frequencies = Counter()
    centers = 0
    for r in records:
        src = r["pubchem"]
        m = Chem.MolFromSmiles(src["SMILES"])
        o = Chem.MolFromSmiles(r["parsed"])
        assert Chem.MolToInchiKey(m) == src["InChIKey"]
        assert Chem.MolToSmiles(
            trim(parent, parent_paths, r["arms"])
        ) == Chem.MolToSmiles(m)
        assert Chem.MolToSmiles(m, False) == Chem.MolToSmiles(o, False)
        sites = rooted_sites(m)
        other = rooted_sites(o)
        paths = path_rows(m)
        assert sites.keys() == other.keys()
        expected_sites = set()
        for copies in groups(m, paths, sites):
            if {sites[p, 1][1] for p in copies} == {"R", "S"}:
                expected_sites.update((p, 1) for p in copies if sites[p, 1][1] == "R")
        actual = {s for s in sites if sites[s] != other[s]}
        assert actual == expected_sites
        assert all(sites[k] == (1, "R") and other[k] == (-1, "S") for k in actual)
        assert (
            canonical(src["SMILES"]) == canonical(r["parsed"])
            if not actual
            else canonical(src["SMILES"]) != canonical(r["parsed"])
        )
        assert [k for k, v in sites.items() if v[0] is None] == [((), 1)]
        # Reject a simple legacy-RDKit explanation. Clear any inherited CIP labels.
        old = Chem.Mol(m)
        Chem.AssignStereochemistry(old, cleanIt=True, force=True)
        for p, row in paths.items():
            for j, atom in enumerate(row[1:6], 1):
                letters = old.GetAtomWithIdx(atom).GetPropsAsDict()
                assert letters.get("_CIPCode", "?") == sites[p, j][1]
        centers += len(sites) - 1
        frequencies[len(actual)] += 1
        reparse.append((src["IUPACName"], r["parsed"]))
    assert frequencies == {0: 14, 1: 14, 2: 8}
    print(
        f"36 trim combinations and {centers} specified centers: 14 exact records, 14 single flips, 8 double flips. All 30 flips explained by the site criterion."
    )


def open_chain(m):
    rows = sugar_rings(m)
    assert len(rows) == 2
    atoms = {v for r in rows for v in r}
    # Walk the aldehyde skeleton to assign open-chain C1..C6.
    (start,) = [
        a.GetIdx()
        for a in m.GetAtoms()
        if a.GetAtomicNum() == 6
        and any(
            b.GetBondType() == Chem.BondType.DOUBLE
            and b.GetOtherAtom(a).GetAtomicNum() == 8
            for b in a.GetBonds()
        )
    ]
    chain = [start]
    while True:
        nexts = [
            i
            for i in neigh(m, chain[-1])
            if m.GetAtomWithIdx(i).GetAtomicNum() == 6 and i not in chain
        ]
        if not nexts:
            break
        (n,) = nexts
        chain.append(n)
    assert len(chain) == 6 and not set(chain) & atoms
    return rows, chain


def open_chain_sites(smiles):
    m = Chem.MolFromSmiles(smiles)
    rdCIPLabeler.AssignCIPLabels(m)
    rows, chain = open_chain(m)
    result = {}
    for row in rows:
        (bridge,) = set(neigh(m, row[1])) - set(row[:6])
        (a,) = set(neigh(m, bridge)) - {row[1]}
        slot = chain.index(a) + 1
        result[slot] = (local(m, row, 1), m.GetAtomWithIdx(row[1]).GetProp("_CIPCode"))
    assert set(result) == {4, 6}
    return result


def cyclic_controls(smiles, reparse):
    m = Chem.MolFromSmiles(smiles)
    _, chain = open_chain(m)
    c1, c5 = chain[0], chain[4]
    (o1,) = [i for i in neigh(m, c1) if m.GetAtomWithIdx(i).GetAtomicNum() == 8]
    (o5,) = [i for i in neigh(m, c5) if m.GetAtomWithIdx(i).GetAtomicNum() == 8]
    v = Chem.RWMol(m)
    v.GetBondBetweenAtoms(c1, o1).SetBondType(Chem.BondType.SINGLE)
    v.AddBond(c1, o5, Chem.BondType.SINGLE)
    Chem.SanitizeMol(v)
    closures = set()
    for tag in (
        Chem.ChiralType.CHI_UNSPECIFIED,
        Chem.ChiralType.CHI_TETRAHEDRAL_CW,
        Chem.ChiralType.CHI_TETRAHEDRAL_CCW,
    ):
        v.GetAtomWithIdx(c1).SetChiralTag(tag)
        closures.add(Chem.MolToSmiles(v))
    controls = json.loads((DATA / "isopanose-cyclic-controls.json").read_text())
    assert {r["pubchem"]["CID"] for r in controls} == {54157542, 91860636, 91861922}
    assert {canonical(r["pubchem"]["SMILES"]) for r in controls} == closures
    for rec in controls:
        src = rec["pubchem"]
        assert canonical(src["SMILES"]) == canonical(rec["parsed"])
        sites = rooted_sites(Chem.MolFromSmiles(src["SMILES"]))
        assert sites[(4,), 1] == (1, "R") and sites[(6,), 1] == (1, "S")
        reparse.append((src["IUPACName"], rec["parsed"]))


def isopanose(reparse):
    d = json.loads((DATA / "isopanose.json").read_text())
    src = d["pubchem"]
    assert (
        src["CID"] == 5461034
        and Chem.MolToInchiKey(Chem.MolFromSmiles(src["SMILES"])) == src["InChIKey"]
    )
    s = src["IUPACName"]
    beginning, rest = s.split("4,6-bis[")
    group = "[(2R,3R,4S,5S,6R)-3,4,5-trihydroxy-6-(hydroxymethyl)oxan-2-yl]oxy"
    assert rest == group + "]hexanal"
    info = json.loads((DATA / "isopanose-name-provenance.json").read_text())["Record"]
    assert info["RecordNumber"] == src["CID"]
    props = info["Section"][0]["Section"][0]["Section"][0]["Information"][0]
    assert props["Value"]["StringWithMarkup"][0]["String"] == s
    assert props["Reference"] == [
        "Computed by Lexichem TK 2.9.3 (PubChem release 2025.09.15)"
    ]
    assert open_chain_sites(src["SMILES"]) == {4: (1, "R"), 6: (1, "S")}
    assert open_chain_sites(d["parsed"]) == {4: (1, "R"), 6: (-1, "R")}
    assert canonical(d["parsed"]) == canonical(d["expanded"]["RR"])
    assert set(d["expanded"]) == {"RR", "RS", "SR", "SS"}
    assert len({canonical(v) for v in d["expanded"].values()}) == 4
    reparse.append((s, d["parsed"]))
    for label, smiles in d["expanded"].items():
        expanded = (
            beginning
            + "4-["
            + group.replace("2R", "2" + label[0])
            + "]-6-["
            + group.replace("2R", "2" + label[1])
            + "]hexanal"
        )
        assert (canonical(smiles) == canonical(src["SMILES"])) == (label == "RS")
        assert (
            "".join(a[1] for _, a in sorted(open_chain_sites(smiles).items())) == label
        )
        reparse.append((expanded, smiles))
    cyclic_controls(src["SMILES"], reparse)
    print(
        "Isopanose: only the separate 4-R,6-S prefixes reproduce the two deposited alpha donors."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", type=Path)
    args = parser.parse_args()
    audits = []
    panel(audits)
    isopanose(audits)
    if args.opsin_jar:
        assert hashlib.sha256(args.opsin_jar.read_bytes()).hexdigest() == OPSIN
        run = subprocess.run(
            ["java", "-Xmx192m", "-jar", str(args.opsin_jar), "-osmi"],
            input="\n".join(n for n, s in audits) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        assert run.stdout.splitlines() == [s for n, s in audits]
        print(f"All {len(audits)} OPSIN outputs reproduced byte for byte.")


if __name__ == "__main__":
    main()
