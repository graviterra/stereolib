"""Independently reconstruct glycan linkages, local parity and CIP data from PubChem SMILES.

Read as deposited. Undefined reducing ends remain unspecified. The two hypothetical
completions are compared only to see which outputs depend on that missing bit.
PUG properties: /rest/pug/compound/cid/444041,11400707,71297330,71297337/
property/Title,IUPACName/JSON and property/MolecularFormula,SMILES,InChIKey,
AtomStereoCount,DefinedAtomStereoCount,UndefinedAtomStereoCount/JSON.
"""

import json
import re
import sys
from collections import Counter, deque
from itertools import combinations
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "docs/papers/data/glucan-ring-motion"
sys.path.insert(0, str(ROOT / "tools"))
from glucopyranose_tree_cip import descriptors

# Only the reference local configuration is required from the monomer. The
# deposited polymers' locants, links and inversions are inferred independently.
REFERENCE_SMILES = "C([C@@H]1[C@H]([C@@H]([C@H]([C@H](O1)O)O)O)O)O"
EXPECTED_SIZE = {444041: 7, 11400707: 11, 71297330: 13, 71297337: 14}
CW, CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def neigh(m, i):
    return [a.GetIdx() for a in m.GetAtomWithIdx(i).GetNeighbors()]


def atomic(m, i):
    return m.GetAtomWithIdx(i).GetAtomicNum()


def sugar_rings(m):
    """For each hexopyranose find ring O, C1 through C5, and exocyclic C6."""
    result = []
    for ring in m.GetRingInfo().AtomRings():
        if len(ring) != 6 or sorted(atomic(m, i) for i in ring) != [6] * 5 + [8]:
            continue
        (oxygen,) = (i for i in ring if atomic(m, i) == 8)
        c1, c5 = neigh(m, oxygen)

        def outer(i, ring=ring):
            (x,) = set(neigh(m, i)) - set(ring)
            return x

        if atomic(m, outer(c1)) == 6:
            c1, c5 = c5, c1
        assert atomic(m, outer(c1)) == 8 and atomic(m, outer(c5)) == 6
        row = [oxygen, c1]
        while row[-1] != c5:
            (v,) = set(neigh(m, row[-1])) & (set(ring) - set(row))
            row.append(v)
        assert len(row) == 6
        result.append((*row, outer(c5)))
    core = [a for r in result for a in r]
    assert len(set(core)) == len(core)
    return result


def local(m, row, j):
    """Tag normalized to previous ring atom, next ring atom, external ligand, implicit H."""
    center = row[j]
    n = neigh(m, center)
    assert len(n) == 3 and m.GetAtomWithIdx(center).GetTotalNumHs() == 1
    prev, next_ = row[j - 1], row[(j + 1) % 6]
    (extra,) = set(n) - {prev, next_}
    perm = tuple(n.index(a) for a in (prev, next_, extra))
    typ = m.GetAtomWithIdx(center).GetChiralTag()
    if typ == Chem.ChiralType.CHI_UNSPECIFIED:
        return None
    assert typ in (CW, CCW)
    return (1 if typ == CW else -1) * (-1) ** sum(
        i > k for i, k in combinations(perm, 2)
    )


def analyze(prop, named, reverse=False):
    m = Chem.MolFromSmiles(prop["SMILES"])
    if reverse:
        m = Chem.RenumberAtoms(m, list(reversed(range(m.GetNumAtoms()))))
    assert Chem.MolToInchiKey(m) == prop["InChIKey"]
    assert rdMolDescriptors.CalcMolFormula(m) == prop["MolecularFormula"]
    cid = prop["CID"]
    rows = sugar_rings(m)
    assert len(rows) == EXPECTED_SIZE[cid]
    assigned, unknown = {}, set()
    rdCIPLabeler.AssignCIPLabels(m)
    for item in Chem.FindPotentialStereo(m):
        assert item.type == Chem.StereoType.Atom_Tetrahedral
        i = item.centeredOn
        if item.specified == Chem.StereoSpecified.Specified:
            assigned[i] = m.GetAtomWithIdx(i).GetProp("_CIPCode")
        else:
            assert item.specified == Chem.StereoSpecified.Unspecified
            unknown.add(i)
    assert set(assigned) | unknown == {a for row in rows for a in row[1:6]}
    assert (
        len(assigned) == prop["DefinedAtomStereoCount"]
        and len(unknown) == prop["UndefinedAtomStereoCount"]
    )
    assert len(assigned) + len(unknown) == prop["AtomStereoCount"]
    count = Counter(assigned.values())
    # Locants within a PubChem systematic name use its own atom numbering.
    # Aggregate letters can nevertheless be checked directly against the source.
    written = Counter(re.findall(r"\d+([RS])(?=[,)])", named["IUPACName"]))
    if cid == 444041:
        assert count == written
    elif not reverse:
        print(
            "  nested systematic-name tokens", dict(written), "whole graph", dict(count)
        )

    lookup = {a: (i, j) for i, row in enumerate(rows) for j, a in enumerate(row)}
    links = {}
    reducing = []
    nac = set()
    for i, row in enumerate(rows):
        (external,) = set(neigh(m, row[1])) - set(row[:6])
        assert atomic(m, external) == 8
        partners = set(neigh(m, external)) - {row[1]}
        if not partners:
            assert m.GetAtomWithIdx(external).GetTotalNumHs() == 1
            reducing.append(i)
        else:
            (target,) = partners
            parent, slot = lookup[target]
            assert parent != i and slot in {2, 3, 4, 6}
            links[i] = parent, slot
        (branch,) = set(neigh(m, row[2])) - set(row[:6])
        if atomic(m, branch) == 7:
            (carbonyl,) = set(neigh(m, branch)) - {row[2]}
            other = set(neigh(m, carbonyl)) - {branch}
            assert sorted(
                (atomic(m, x), m.GetBondBetweenAtoms(carbonyl, x).GetBondTypeAsDouble())
                for x in other
            ) == [(6, 1), (8, 2)]
            nac.add(i)
        else:
            assert atomic(m, branch) == 8

    ref = Chem.MolFromSmiles(REFERENCE_SMILES)
    (refrow,) = sugar_rings(ref)
    base = [local(ref, refrow, j) for j in range(1, 6)]
    if cid == 444041:
        assert not nac and not reducing and not unknown and count == {"R": 28, "S": 7}
        assert len(links) == 7 and all(slot == 4 for parent, slot in links.values())
        walk = []
        k = 0
        while k not in walk:
            walk.append(k)
            k = links[k][0]
        assert k == 0 and len(walk) == 7
        assert all([local(m, row, j) for j in range(1, 6)] == base for row in rows)
        assert all("".join(assigned[a] for a in row[1:6]) == "RRRSR" for row in rows)
        return len(rows), count, 0, None, len(nac), ((4, 7),)
    (root,) = reducing
    assert unknown == {rows[root][1]} and len(nac) == 2 and root in nac
    queue = deque([root])
    order = []
    ordered_links = []
    while queue:
        v = queue.popleft()
        assert v not in order
        order.append(v)
        children = sorted((s, i) for i, (p, s) in links.items() if p == v)
        assert len({s for s, _ in children}) == len(children)
        for s, i in children:
            ordered_links.append((len(order) - 1, s))
            queue.append(i)
    assert len(order) == len(rows) and len(links) == len(rows) - 1
    branch_count = sum(n > 1 for n in Counter(p for p, _ in links.values()).values())
    assert branch_count > 0
    flips = set()
    missing = set()
    for c, i in enumerate(order):
        for j in range(1, 6):
            p = local(m, rows[i], j)
            if p is None:
                missing.add((c, j))
            elif p != base[j - 1]:
                flips.add((c, j))
    assert missing == {(0, 1)}
    nsites = {c for c, i in enumerate(order) if i in nac}
    expected = [
        descriptors(ordered_links, flips | extra, n_acetyl=nsites)
        for extra in (set(), missing)
    ]
    for c, i in enumerate(order):
        for j, a in enumerate(rows[i][1:6]):
            options = {w[c][j] for w in expected}
            assert options == ({assigned[a]} if a in assigned else {"R", "S"}), (
                cid,
                c,
                j,
                options,
                assigned.get(a),
            )
    return (
        len(rows),
        count,
        branch_count,
        "reducing GlcNAc C1",
        len(nac),
        tuple(sorted(Counter(s for _, s in links.values()).items())),
    )


def rooted_sites(m):
    """Address a stereocenter by the path of acceptor locants and its own carbon locant."""
    rows = sugar_rings(m)
    lookup = {a: (r, j) for r, row in enumerate(rows) for j, a in enumerate(row)}
    upstream = {}
    for r, row in enumerate(rows):
        (o,) = set(neigh(m, row[1])) - set(row[:6])
        nexts = set(neigh(m, o)) - {row[1]}
        if nexts:
            (a,) = nexts
            upstream[r] = lookup[a]

    def path(r):
        seen = set()
        out = []
        while r in upstream:
            assert r not in seen
            seen.add(r)
            r, s = upstream[r]
            out.append(s)
        return tuple(reversed(out))

    assert len(upstream) == len(rows) - 1 and len(
        {path(r) for r in range(len(rows))}
    ) == len(rows)
    rdCIPLabeler.AssignCIPLabels(m)
    return {
        (path(r), j): (
            local(m, row, j),
            m.GetAtomWithIdx(row[j]).GetProp("_CIPCode")
            if m.GetAtomWithIdx(row[j]).HasProp("_CIPCode")
            else "?",
        )
        for r, row in enumerate(rows)
        for j in range(1, 6)
    }


def different_sites(reference, query):
    a, b = map(Chem.MolFromSmiles, (reference, query))
    assert Chem.MolToSmiles(a, isomericSmiles=False) == Chem.MolToSmiles(
        b, isomericSmiles=False
    )
    s, t = map(rooted_sites, (a, b))
    assert s.keys() == t.keys() and [k for k, v in s.items() if v[0] is None] == [
        ((), 1)
    ]
    assert [k for k, v in t.items() if v[0] is None] == [((), 1)]
    return {k: (v, t[k]) for k, v in s.items() if v != t[k]}


def check_name_roundtrips(props, names, jar=None):
    import gzip
    import subprocess
    from hashlib import sha256

    rows = list(props)
    base = [names[cid]["IUPACName"] for cid in rows]
    edits = {444041: (), 11400707: (94, 293), 71297330: (423,), 71297337: (488,)}
    common_path = ((4, 4, 6, 3), 1)
    extra_path = ((4, 4, 3, 2), 1)
    mismatches = {
        11400707: {common_path, extra_path},
        71297330: {common_path},
        71297337: {common_path},
    }
    identified = {cid: {} for cid in mismatches}
    selected = []
    trials = []
    labels = []
    for cid, source in zip(rows, base, strict=True):
        s = list(source)
        for i in edits[cid]:
            assert source[i - 1 : i + 1] == "2S"
            s[i] = "R"
        selected.append("".join(s))
        if cid != 444041:
            for token in re.finditer(r"\d+([RS])(?=[,)])", source):
                i = token.start(1)
                trials.append(
                    source[:i] + ("R" if source[i] == "S" else "S") + source[i + 1 :]
                )
                labels.append((cid, i))
    assert len(trials) == 187
    original = (DATA / "pubchem-external-names.opsin-2.10.0.smi").read_text()
    repaired = (DATA / "pubchem-external-opsin-selected-edits.smi").read_text()
    with gzip.open(DATA / "pubchem-external-opsin-single-swaps.smi.gz", "rt") as f:
        swapped = f.read()
    if jar is not None:
        assert (
            sha256(jar.read_bytes()).hexdigest()
            == "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45"
        )
        all_inputs = [*base, *selected, *trials]
        result = subprocess.run(
            ["java", "-Xmx512m", "-jar", str(jar), "-osmi"],
            input="\n".join(all_inputs) + "\n",
            capture_output=True,
            text=True,
            check=True,
            timeout=180,
        )
        assert (
            result.stdout.splitlines() == (original + repaired + swapped).splitlines()
        )
    for cid, sm, rsm in zip(
        rows, original.splitlines(), repaired.splitlines(), strict=True
    ):
        pub = props[cid]["SMILES"]
        mol, first, fixed = map(Chem.MolFromSmiles, (pub, sm, rsm))
        assert Chem.MolToSmiles(fixed) == Chem.MolToSmiles(mol) and Chem.MolToInchi(
            fixed
        ) == Chem.MolToInchi(mol)
        if cid == 444041:
            assert Chem.MolToSmiles(first) == Chem.MolToSmiles(mol)
            continue
        delta = different_sites(pub, sm)
        assert set(delta) == mismatches[cid] and set(delta.values()) == {
            ((1, "R"), (-1, "S"))
        }
        assert Chem.MolToInchiKey(first) != props[cid]["InChIKey"]
    for (cid, i), sm in zip(labels, swapped.splitlines(), strict=True):
        diff = different_sites(props[cid]["SMILES"], sm)
        if len(diff) < len(mismatches[cid]):
            assert len(diff) + 1 == len(mismatches[cid]) and set(diff) < mismatches[cid]
            identified[cid][i] = mismatches[cid] - set(diff)
    assert identified == {
        11400707: {94: {extra_path}, 293: {common_path}},
        71297330: {423: {common_path}},
        71297337: {488: {common_path}},
    }
    print(
        "Four names parsed, three stereo mismatches localized. All 187 single swaps checked; selected edits restore the deposited stereographs and full Standard InChIs."
    )


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--opsin-jar",
        type=Path,
        help="rerun the original and edited names with the pinned OPSIN 2.10.0 CLI",
    )
    args = parser.parse_args()

    def data(stem):
        return {
            r["CID"]: r
            for r in json.loads((DATA / stem).read_text())["PropertyTable"][
                "Properties"
            ]
        }

    props = data("pubchem-external-controls.json")
    names = data("pubchem-external-names.json")
    assert set(props) == set(names) == set(EXPECTED_SIZE)
    for cid, row in props.items():
        result = analyze(row, names[cid])
        assert analyze(row, names[cid], True) == result
        n, counts, branches, missing, nac, slots = result
        print(
            f"{cid} {names[cid]['Title']}: {n} pyranose rings, {counts['R']} R, {counts['S']} S; {branches} branched residues, {nac} N-acetyl residues; unknown {missing}; acceptor locants {slots}"
        )

    check_name_roundtrips(props, names, args.opsin_jar)


if __name__ == "__main__":
    main()
