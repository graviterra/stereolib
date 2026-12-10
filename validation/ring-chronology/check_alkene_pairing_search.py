"""Independent skeleton permutation census and signed remote-frame controls."""

from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_pairing_action import analyze_pairing, verify_action
from check_cage_tree_rankings import molecule as cage_pair

SINGLE, DOUBLE = Chem.BondType.SINGLE, Chem.BondType.DOUBLE
CIS, TRANS = Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS
FLAGS = tuple(product((False, True), repeat=3))


def graph_mol(n, edges):
    rw = Chem.RWMol()
    for _ in range(n):
        rw.AddAtom(Chem.Atom(6))
    rw.AddBond(0, 1, DOUBLE)
    for u, v in edges:
        rw.AddBond(u, v, SINGLE)
    m = rw.GetMol()
    Chem.SanitizeMol(m)
    return Chem.AddHs(m)


def brute_actions(n, edges, mol, maps):
    """Enumerate every heavy-atom permutation fixing the axis set, then lift H locally."""
    ports = [tuple(w.GetIdx() for w in mol.GetAtomWithIdx(u).GetNeighbors()
                   if w.GetIdx() != 1-u) for u in (0, 1)]
    expected = set()
    for image in maps:
        if any(tuple(sorted((image[i], image[j]))) not in edges for i,j in edges):
            continue
        for swap, left, right in FLAGS:
            if swap != bool(image[0]):
                continue
            if all((p >= n and q >= n) or (p < n and image[p] == q)
                   for s,flip in enumerate((left,right))
                   for k,p in enumerate(ports[s]) for q in [ports[s ^ swap][k ^ flip]]):
                expected.add((swap,left,right))
    return expected


def check_panel(mol, index, expected=None):
    result = analyze_pairing(mol, index)
    assert all(a.status in ("witness","excluded") for a in result.actions)
    actual = {(a.swap_ends,a.flip_left,a.flip_right) for a in result.actions if a.image is not None}
    assert actual and all(verify_action(mol,index,a) for a in result.actions if a.image is not None)
    assert result.orbit_count == (1 if any(u != v for _,u,v in actual) else 2)
    if expected is not None:
        assert actual == expected, (expected, actual)
    return result


def census(visit_unlabelled=None):
    total = Counter()
    for n in range(2, 7):
        optional = [e for e in combinations(range(n), 2) if e != (0,1)]
        indices = {e:i for i,e in enumerate(optional)}
        maps = [head + rest for head in ((0,1),(1,0)) for rest in permutations(range(2,n))]
        seen = set()
        counts = Counter()
        for mask in range(1 << len(optional)):
            if mask in seen:
                continue
            edges = {e for i,e in enumerate(optional) if mask & (1 << i)}
            neighbors = [set() for _ in range(n)]
            for i,j in edges | {(0,1)}:
                neighbors[i].add(j)
                neighbors[j].add(i)
            if any(len(ns) > (3 if v < 2 else 4) for v,ns in enumerate(neighbors)):
                continue
            reached = {0}
            stack = [0]
            while stack:
                for v in neighbors[stack.pop()] - reached:
                    reached.add(v)
                    stack.append(v)
            if len(reached) != n:
                continue
            for image in maps:
                seen.add(sum(1 << indices[tuple(sorted((image[i],image[j])))] for i,j in edges))
            m = graph_mol(n, sorted(edges))
            expected = brute_actions(n, edges, m, maps)
            result = check_panel(m, 0, expected)
            counts[result.orbit_count] += 1
            if visit_unlabelled is not None:
                visit_unlabelled(Chem.Mol(m))
            # One 13C at the focus removes exactly the end-exchanging maps.
            m.GetAtomWithIdx(0).SetIsotope(13)
            check_panel(m, 0, {f for f in expected if not f[0]})
        total.update(counts)
        print(n, sum(counts.values()), counts[1], counts[2], sep="\t")
    return total


def stereo_controls():
    reader = Path(__file__).resolve().parents[2] / "tools" / "polycyclic_alkene_priority.py"
    command = [sys.executable, str(reader), "--pairing-orbits"]
    rejected = subprocess.run(command + ["C=C[B@](F)Cl"], capture_output=True, text=True)
    assert rejected.returncode == 2 and "stereochemical tag on boron" in rejected.stderr
    accepted = subprocess.run(command + ["C=CB(F)Cl"], capture_output=True, text=True, check=True)
    assert json.loads(accepted.stdout)["orbit_count"] == 1
    m = Chem.MolFromSmiles("ClC(F)=C(C=C(F)Br)C=C(F)Br")
    focus = m.GetBondBetweenAtoms(1,3).GetIdx()
    a,b = (m.GetBondBetweenAtoms(i,i+1) for i in (4,8))
    a.SetStereoAtoms(3,6)
    a.SetStereo(CIS)
    b.SetStereoAtoms(3,11)
    b.SetStereo(TRANS)
    assert check_panel(m,focus).orbit_count == 1
    b.SetStereo(CIS)
    assert check_panel(m,focus).orbit_count == 2
    b.SetStereo(Chem.BondStereo.STEREONONE)
    assert check_panel(m,focus).orbit_count == 2
    # Equal remote stereo under endpoint reversal of the remote bond itself.
    n = Chem.MolFromSmiles("BrC(F)=CC(=C(F)Cl)C=C(F)Br")
    focus = n.GetBondBetweenAtoms(4,5).GetIdx()
    a,b = (n.GetBondBetweenAtoms(i,j) for i,j in ((1,3),(8,9)))
    a.SetStereoAtoms(2,4)
    a.SetStereo(CIS)
    b.SetStereoAtoms(4,10)
    b.SetStereo(CIS)
    assert check_panel(n,focus).orbit_count == 1
    b.SetStereo(TRANS)
    assert check_panel(n,focus).orbit_count == 2
    trienes = Chem.MolFromSmiles(r"FC(Cl)=C(C/C=C/C=C/C=C/F)C/C=C/C=C\C=C\F")
    assert check_panel(trienes, 2).orbit_count == 2
    for index in (7, 15):
        trienes.GetBondWithIdx(index).SetStereo(Chem.BondStereo.STEREONONE)
    try:
        analyze_pairing(trienes, 2)
    except ValueError as exc:
        assert "unrecorded remote alkene geometry" in str(exc)
    else:
        raise AssertionError("Two shared slashes still encode the middle alkene geometry")
    # A single carrier slash can serve the adjacent recorded double bond
    # without specifying geometry on this unassigned middle double bond.
    for index in (8, 16):
        trienes.GetBondWithIdx(index).SetBondDir(Chem.BondDir.NONE)
    assert check_panel(trienes, 2).orbit_count == 1
    for smi, count in (("ClC(F)=C([C@H](Cl)Br)[C@H](Cl)Br",1),
                       ("ClC(F)=C([C@H](Cl)Br)[C@@H](Cl)Br",2)):
        m = Chem.MolFromSmiles(smi)
        assert check_panel(m,m.GetBondBetweenAtoms(1,3).GetIdx()).orbit_count == count
    for left,right,count in (("1100","0011",1),("0011","0101",2)):
        m = cage_pair(left,right,True)
        assert check_panel(m,m.GetBondBetweenAtoms(1,3).GetIdx()).orbit_count == count
    m = Chem.MolFromSmiles("C1=C(C)CCCCCC1")
    # A smaller budget may leave subactions undecided, never reverse the answer.
    focus = m.GetBondBetweenAtoms(0,1).GetIdx()
    exact = check_panel(m,focus)
    for budget in (0,1,2):
        limited = analyze_pairing(m, focus, max_states=budget)
        assert limited.orbit_count in (None,exact.orbit_count)
        assert limited.states <= budget
    print("Passed remote tetrahedral, remote alkene, cage and state-budget controls")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("heavy_atoms\taxes\tone_orbit\ttwo_orbits")
    total = census()
    print("Total",sum(total.values()),total[1],total[2],sep="\t")
    stereo_controls()
