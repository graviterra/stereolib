"""Check six acyclic Rule 1a reporters per tagged sugar carbon and fructan linkage collisions."""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

from check_glucopyranose_tree_cip import links_for, trees
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_rule1a_reporter import compare_carriers, from_smiles
from rooted_occurrence_certificate import CCW, CW, Witness

DATA = ROOT / "docs/papers/data/oxygen-reporters/glycans.json"
HISTORICAL = ROOT / "docs/papers/ring-and-pendant-recovery/pubchem.json"
BETA = "OC[C@H]1O[C@](O)(CO)[C@@H](O)[C@@H]1O"  # ChEBI:28645
FRUCTOSE_WORD = "RSSR"  # C2, C3, C4, C5
CAPPED_WORD = "SSSR"  # fructose at the sucrose interface
GLUCOSE_WORD = "RRSSR"  # sucrose glucose C1..C5


def intact_letters(mol):
    m = Chem.Mol(mol)
    for a in m.GetAtoms():
        if a.HasProp("_CIPCode"):
            a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    return {
        a.GetIdx(): a.GetProp("_CIPCode") for a in m.GetAtoms() if a.HasProp("_CIPCode")
    }


def certify(mol):
    """Return each tagged center's reconstructed hand and all six reporter certificates."""
    m = Chem.AddHs(mol)
    intact = intact_letters(mol)
    centers = {}
    for a in m.GetAtoms():
        if a.GetChiralTag() not in (CW, CCW):
            continue
        focus = a.GetIdx()
        ports = tuple(n.GetIdx() for n in a.GetNeighbors())
        assert len(ports) == 4
        pairs = []
        wins = Counter({p: 0 for p in ports})
        for pair in combinations(ports, 2):
            result = compare_carriers(mol, focus, pair)
            assert result.status == "strict", (focus, pair, result)
            probe = from_smiles(result.reporter_smiles)
            assert probe.GetRingInfo().NumRings() == 0 and all(
                a.GetIsotope() == 0 for a in probe.GetAtoms()
            )
            assert all(
                b.GetBondType() == Chem.BondType.SINGLE for b in probe.GetBonds()
            )
            assert tuple(intact_letters(probe).values()) == (result.clockwise,)
            wins[result.senior] += 1
            pairs.append(
                {
                    "ports": pair,
                    "senior": result.senior,
                    "sphere": result.sphere,
                    "probe_hand": result.clockwise,
                    "reporter": result.reporter_smiles,
                }
            )
        assert sorted(wins.values()) == [0, 1, 2, 3]
        order = tuple(sorted(ports, key=wins.__getitem__, reverse=True))
        odd = Witness(focus, (focus,), ports, order).odd
        letter = "R" if (a.GetChiralTag() == CW) ^ odd else "S"
        assert letter == intact[focus], (focus, letter, intact[focus])
        centers[focus] = {
            "letter": letter,
            "order": order,
            "pairs": pairs,
            "sphere": max(p["sphere"] for p in pairs),
        }
    assert centers and centers.keys() == intact.keys()
    return centers


def residue_sites(mol):
    """Read carbon locants on fructofuranose and glucopyranose rings of the fructan panel."""
    rows = []
    for ring in mol.GetRingInfo().AtomRings():
        if len(ring) not in (5, 6):
            continue
        (oxygen,) = (i for i in ring if mol.GetAtomWithIdx(i).GetAtomicNum() == 8)
        neighbors = mol.GetAtomWithIdx(oxygen).GetNeighbors()
        (anom,) = (
            a.GetIdx()
            for a in neighbors
            if sum(n.GetAtomicNum() == 8 for n in a.GetNeighbors()) == 2
        )
        step = 1 if ring[(ring.index(oxygen) + 1) % len(ring)] == anom else -1
        carbons = [
            ring[(ring.index(oxygen) + step * j) % len(ring)]
            for j in range(1, len(ring))
        ]
        rows.append(carbons)
    return rows


def word(letters, sites):
    return "".join(letters[i] for i in sites)


def sucrose_panel_signature(mol, letters):
    """Read glucosyl C1..5, interface fructosyl C2..5, and remaining fructosyl words."""
    rows = residue_sites(mol)
    (glucose,) = (r for r in rows if len(r) == 5)
    fructoses = [r for r in rows if len(r) == 4]
    (core,) = (
        r for r in fructoses if len(Chem.GetShortestPath(mol, glucose[0], r[0])) == 3
    )
    return (
        word(letters, glucose),
        word(letters, core),
        sorted(word(letters, r) for r in fructoses if r != core),
    )


def fructan(n, links, sucrose=None):
    """Construct specified C2→O1/O6 links, retaining the donor oxygen and the four hands."""
    m = Chem.RWMol()
    acceptors = []
    donor_oxygens = []
    for i in range(n):
        unit = (
            Chem.Mol(sucrose)
            if i == 0 and sucrose is not None
            else Chem.MolFromSmiles(BETA)
        )
        (row,) = (r for r in residue_sites(unit) if len(r) == 4)
        c2, c5 = row[0], row[-1]
        offset = m.GetNumAtoms()
        handles = {}
        sites = [(1, c2), (6, c5)]
        if i == 0 and sucrose is not None:
            (glucose,) = (r for r in residue_sites(unit) if len(r) == 5)
            sites.append(("glucose O6", glucose[-1]))
        ring_atoms = set().union(*residue_sites(unit))
        for slot, attached in sites:
            (ch2,) = (
                a
                for a in unit.GetAtomWithIdx(attached).GetNeighbors()
                if a.GetAtomicNum() == 6 and a.GetIdx() not in ring_atoms
            )
            (hydroxyl,) = (a for a in ch2.GetNeighbors() if a.GetAtomicNum() == 8)
            handles[slot] = offset + ch2.GetIdx(), offset + hydroxyl.GetIdx()
        acceptors.append(handles)
        oxygens = [
            a.GetIdx()
            for a in unit.GetAtomWithIdx(c2).GetNeighbors()
            if a.GetAtomicNum() == 8 and a.GetDegree() == 1
        ]
        donor_oxygens.append(offset + oxygens[0] if oxygens else None)
        m.InsertMol(unit)
    removed = set()
    donated = set()
    for child, parent, slot in links:
        c, o = acceptors[parent][slot]
        assert o not in removed and child not in donated and child != parent
        removed.add(o)
        donated.add(child)
        m.AddBond(donor_oxygens[child], c, Chem.BondType.SINGLE)
    for i in sorted(removed, reverse=True):
        m.RemoveAtom(i)
    mol = m.GetMol()
    Chem.SanitizeMol(mol)
    return mol


def fructose_tree_links(tree, offset):
    # The historical enumerator names its first slot 4; here the first slot is fructosyl O1.
    return [
        (offset + c, offset + p, 1 if s == 4 else 6)
        for c, (p, s) in enumerate(links_for(tree), 1)
    ]


def catalan(n):
    return comb(2 * n, n) // (n + 1)


def check_family(sucrose):
    """Enumerate the two anchored trees, enforcing unique constitutional SMILES and local words."""
    counts = {}
    for n in range(1, 6):
        structures = set()
        core_only = 0
        for k in range(1, n + 1):
            for core in trees(k):
                for branch in trees(n - k):
                    edges = fructose_tree_links(core, 0)
                    if branch is not None:
                        edges.extend(
                            [(k, 0, "glucose O6"), *fructose_tree_links(branch, k)]
                        )
                    else:
                        core_only += 1
                    mol = fructan(n, edges, sucrose)
                    assert sucrose_panel_signature(mol, intact_letters(mol)) == (
                        GLUCOSE_WORD,
                        CAPPED_WORD,
                        [FRUCTOSE_WORD] * (n - 1),
                    )
                    key = Chem.MolToSmiles(mol, isomericSmiles=False)
                    assert key not in structures
                    structures.add(key)
        assert core_only == catalan(n) and len(structures) == catalan(n + 1) - catalan(
            n
        )
        counts[n] = {
            "fructose_slots_only": core_only,
            "including_glucose_O6": len(structures),
        }
    return counts


def panel():
    cases = json.loads(DATA.read_text())
    controls = [
        x
        for x in json.loads(HISTORICAL.read_text())
        if x["compound"] in ("sucrose", "raffinose", "stachyose")
    ]
    cases += [
        {
            "name": x["compound"],
            "id": f"CID {x['CID']}",
            "smiles": x["SMILES"],
            "inchikey": x["InChIKey"],
            "historical": True,
        }
        for x in controls
    ]
    sucrose = from_smiles(next(x["smiles"] for x in cases if x["name"] == "sucrose"))
    by_name = {x["name"]: x for x in cases}
    pure_cycle = fructan(6, [(i, (i + 1) % 6, 1) for i in range(6)])
    assert Chem.MolToInchiKey(pure_cycle) == by_name["cycloinulohexaose"]["inchikey"]
    assert Chem.MolToInchiKey(fructan(2, [(1, 0, 1)])) == next(
        x["inchikey"] for x in cases if x["id"] == "CHEBI:146129"
    )
    for name, n, links in [
        ("neokestose", 2, [(1, 0, "glucose O6")]),
        ("1-kestose", 2, [(1, 0, 1)]),
        ("6-kestose", 2, [(1, 0, 6)]),
        ("nystose", 3, [(1, 0, 1), (2, 1, 1)]),
        ("bifurcose", 3, [(1, 0, 1), (2, 0, 6)]),
    ]:
        assert (
            Chem.MolToInchiKey(fructan(n, links, sucrose)) == by_name[name]["inchikey"]
        )
    generated = {}
    for n in (7, 8):
        name = {7: "cycloinuloheptaose", 8: "cycloinulooctaose"}[n]
        generated[name] = fructan(n, [(i, (i + 1) % n, 1) for i in range(n)])
    # P-2, Kushibe et al. (1996), DOI 10.1271/bbb.60.1677, Figure 3.
    p2 = fructan(7, [(i, (i + 1) % 6, 1) for i in range(6)] + [(6, 0, 6)])
    cf7 = generated["cycloinuloheptaose"]
    assert (
        rdMolDescriptors.CalcMolFormula(p2)
        == rdMolDescriptors.CalcMolFormula(cf7)
        == "C42H70O35"
    )
    assert Chem.MolToSmiles(p2, isomericSmiles=False) != Chem.MolToSmiles(
        cf7, isomericSmiles=False
    )
    generated["6-O-beta-D-fructofuranosylcycloinulohexaose (P-2)"] = p2
    n = 31
    generated["31-residue 2-to-6 chain"] = fructan(
        n, [(i, i - 1, 6) for i in range(1, n)]
    )
    generated["31-residue 2-to-1/6 binary tree"] = fructan(
        n, [(i, (i - 1) // 2, 1 if i % 2 else 6) for i in range(1, n)]
    )
    return cases, sucrose, generated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        help="save every pairwise acyclic reporter and the summary",
    )
    args = parser.parse_args()
    cases, sucrose, generated = panel()
    summary = {}
    detail = {}
    signatures = {}
    cases += [
        {"name": name, "id": "constructed", "smiles": Chem.MolToSmiles(mol)}
        for name, mol in generated.items()
    ]
    for case in cases:
        name = case["name"]
        mol = from_smiles(case["smiles"])
        if "inchikey" in case:
            assert Chem.MolToInchiKey(mol) == case["inchikey"]
        centers = certify(mol)
        letters = {i: c["letter"] for i, c in centers.items()}
        if name in (
            "sucrose",
            "1-kestose",
            "6-kestose",
            "neokestose",
            "bifurcose",
            "nystose",
            "1F-fructofuranosylnystose",
        ):
            signatures[name] = sucrose_panel_signature(mol, letters)
            assert signatures[name] == (
                GLUCOSE_WORD,
                CAPPED_WORD,
                [FRUCTOSE_WORD] * ((len(centers) - 9) // 4),
            )
        if name in generated or name == "cycloinulohexaose":
            rows = residue_sites(mol)
            assert 4 * len(rows) == len(centers) and all(
                word(letters, r) == FRUCTOSE_WORD for r in rows
            )
            assert max(c["sphere"] for c in centers.values()) == 3
        depths = Counter(c["sphere"] for c in centers.values())
        hardest = next(
            (i, p)
            for i, c in centers.items()
            for p in c["pairs"]
            if p["sphere"] == max(depths)
        )
        summary[name] = {
            "id": case["id"],
            "centers": len(centers),
            "sphere_counts": dict(sorted(depths.items())),
            "hardest_focus": hardest[0],
            "hardest_pair": hardest[1],
            "historical": case.get("historical", False),
        }
        detail[name] = {"smiles": case["smiles"], "centers": centers}
        print(name, len(centers), sorted(depths.items()), flush=True)
    assert (
        signatures["bifurcose"] == signatures["nystose"]
        and signatures["1-kestose"]
        == signatures["6-kestose"]
        == signatures["neokestose"]
    )
    assert len(summary) == 24 and sum(r["centers"] for r in summary.values()) == 620
    depths = Counter()
    for record in summary.values():
        depths.update(record["sphere_counts"])
    assert depths == {2: 301, 3: 316, 4: 3}
    counts = check_family(sucrose)
    print(
        "Distinct sucrose-capped fructan trees at each fructosyl count, all sharing their full letter array:",
        counts,
    )
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        for file, obj in [
            (
                "summary.json",
                {
                    "rdkit": rdBase.rdkitVersion,
                    "total_centers": sum(depths.values()),
                    "total_reporters": 6 * sum(depths.values()),
                    "sphere_counts": dict(sorted(depths.items())),
                    "cases": summary,
                    "signatures": signatures,
                    "sucrose_capped_trees": counts,
                },
            ),
            ("reporters.json", detail),
        ]:
            (args.output / file).write_text(json.dumps(obj, indent=2) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
