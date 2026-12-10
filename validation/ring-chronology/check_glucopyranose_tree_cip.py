"""Compare the local glucan CIP rule to full RDKit assignments under atom renumbering."""

import random
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from glucopyranose_tree_cip import descriptors, network_descriptors

MONOMER = "C([C@@H]1[C@H]([C@@H]([C@H]([C@H](O1)O)O)O)O)O"
POSITIONS = {2: (8, 4), 3: (9, 3), 4: (10, 2), 6: (11, 0)}


def molecule(links, inversions=(), n_acetyl=()):
    return network_molecule(
        len(links) + 1,
        [(i, p, s) for i, (p, s) in enumerate(links, 1)],
        inversions,
        n_acetyl,
    )


def network_molecule(n, edges, inversions, n_acetyl):
    mon = Chem.MolFromSmiles(MONOMER)
    mol = Chem.RWMol()
    for _ in range(n):
        mol.InsertMol(mon)
    for i, j in inversions:
        mol.GetAtomWithIdx(12 * i + 6 - j).InvertChirality()
    for residue in sorted(n_acetyl):
        nitrogen = 12 * residue + POSITIONS[2][0]
        mol.GetAtomWithIdx(nitrogen).SetAtomicNum(7)
        carbonyl = mol.AddAtom(Chem.Atom(6))
        oxygen = mol.AddAtom(Chem.Atom(8))
        methyl = mol.AddAtom(Chem.Atom(6))
        mol.AddBond(nitrogen, carbonyl, Chem.BondType.SINGLE)
        mol.AddBond(carbonyl, oxygen, Chem.BondType.DOUBLE)
        mol.AddBond(carbonyl, methyl, Chem.BondType.SINGLE)
    removed = set()
    for child, parent, slot in edges:
        o, c = POSITIONS[slot]
        assert 0 <= parent < n and child != parent and 12 * parent + o not in removed
        removed.add(12 * parent + o)
        # Replacing the final neighbour, without changing local tetrahedral order.
        assert (
            mol.GetAtomWithIdx(12 * parent + c).GetNeighbors()[-1].GetIdx()
            == 12 * parent + o
        )
        mol.AddBond(12 * parent + c, 12 * child + 7, Chem.BondType.SINGLE)
    for i in sorted(removed, reverse=True):
        mol.RemoveAtom(i)
    m = mol.GetMol()
    Chem.SanitizeMol(m)
    ids = {
        divmod(atom, 12): i
        for i, atom in enumerate(a for a in range(12 * n) if a not in removed)
    }
    return m, ids


def check(links, flips=(), reverse=False, n_acetyl=()):
    m, ids = molecule(links, flips, n_acetyl)
    if reverse:
        n = m.GetNumAtoms()
        m = Chem.RenumberAtoms(m, list(reversed(range(n))))
        ids = {k: n - 1 - i for k, i in ids.items()}
    for a in m.GetAtoms():
        if a.HasProp("_CIPCode"):
            a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    obs = [
        "".join(
            m.GetAtomWithIdx(ids[r, 6 - j]).GetProp("_CIPCode") for j in range(1, 6)
        )
        for r in range(len(links) + 1)
    ]
    assert obs == descriptors(links, flips, n_acetyl), (
        links,
        flips,
        obs,
        descriptors(links, flips, n_acetyl),
    )
    return m, obs


@lru_cache(None)
def trees(n):
    if n == 0:
        return (None,)
    return tuple(
        (a, b) for i in range(n) for a, b in product(trees(i), trees(n - 1 - i))
    )


def links_for(tree):
    result = []

    def walk(p, t):
        for s, c in zip((4, 6), t):
            if c is not None:
                result.append((p, s))
                walk(len(result), c)

    walk(0, tree)
    return result


if __name__ == "__main__":
    print("RDKit", rdBase.rdkitVersion)
    total = 0
    for n in range(1, 9):
        counts = Counter()
        for t in trees(n):
            links = links_for(t)
            _, words = check(links, reverse=total % 2 == 0)
            k = sum(slot == 6 for _, slot in links)
            counts[k] += 1
            total += 1
            assert "".join(words).count("S") == n + 2 * (k + 1)
        assert all(counts[k] == comb(n, k) * comb(n, k + 1) // n for k in range(n))
    print(total, "unlabelled rooted 4/6-linkage topologies through eight residues")
    # All 5 donor roles x 16 possible sets of acceptor slots in the focal residue.
    contexts = 0
    for donor in (None, 2, 3, 4, 6):
        for k in range(5):
            for slots in combinations(POSITIONS, k):
                start = [] if donor is None else [(0, donor)]
                focal = len(start)
                links = start + [(focal, s) for s in slots]
                check(links)
                for mask in range(32):
                    check(
                        links,
                        [(focal, j + 1) for j in range(5) if mask & (1 << j)],
                        reverse=mask % 2 == 1,
                    )
                contexts += 1
    print(contexts, "donor/acceptor contexts; all 32 focal epimers each")
    extra = 0
    for parent_n, focal_n in product((False, True), repeat=2):
        for donor in (2, 3, 4, 6):
            if parent_n and donor == 2:
                continue
            for mask in range(16):
                slots = [s for b, s in enumerate(POSITIONS) if mask & (1 << b)]
                if focal_n and 2 in slots:
                    continue
                links = [(0, donor)] + [(1, s) for s in slots]
                acetyl = ({0} if parent_n else set()) | ({1} if focal_n else set())
                for j in range(32):
                    flips = [(1, b + 1) for b in range(5) if j & (1 << b)]
                    check(links, flips, reverse=bool(j % 2), n_acetyl=acetyl)
                extra += 1
    print(
        extra,
        "linked parent/focal acetylation and acceptor contexts, all 32 focal epimers each",
    )
    rng = random.Random(221)
    for n in (12, 24, 48, 96):
        pending = [(0, s) for s in POSITIONS]
        links = []
        for i in range(1, n):
            links.append(pending.pop(rng.randrange(len(pending))))
            pending.extend((i, s) for s in POSITIONS)
        flips = [(i, j) for i in range(n) for j in range(1, 6) if rng.randrange(2)]
        check(links, flips, reverse=True)
        print(n, "residue mixed-linkage, mixed-stereo tree matched")
    # Changing only which O6 carries the side chain leaves all 60 letters unchanged.
    keys = []
    baseline = None
    for p in (1, 3, 5):
        links = [(i, 4) for i in range(7)] + [(p, 6), (8, 4), (9, 4), (10, 4)]
        m, observed = check(links)
        if keys:
            assert baseline == observed
        baseline = observed
        keys.append(Chem.MolToInchiKey(m))
    assert len(set(keys)) == 3
    print("Identical 60-letter assignments on three branch-position isomers:", *keys)

    # Cycle at residue level. The shortest possible two-residue return has
    # six atom-level bonds, longer than every constitutional comparison.
    cycles = 0
    for n in (2, 3, 4, 7, 12):
        cases = (
            list(product(POSITIONS, repeat=n))
            if n <= 3
            else [
                tuple(rng.choice(tuple(POSITIONS)) for _ in range(n)) for _ in range(36)
            ]
        )
        for slots in cases:
            edges = [(j, (j + 1) % n, s) for j, s in enumerate(slots)]
            acetyl = {
                j for j in range(n) if slots[(j - 1) % n] != 2 and rng.randrange(2)
            }
            # Add a side arm, even to reciprocal rings, on alternate trials.
            size = n
            if cycles % 2:
                side = next(s for s in (3, 4, 6) if s != slots[-1])
                edges.append((n, 0, side))
                size += 1
            flips = [
                (j, c) for j in range(size) for c in range(1, 6) if rng.randrange(2)
            ]
            mol, ids = network_molecule(size, edges, flips, acetyl)
            for a in mol.GetAtoms():
                if a.HasProp("_CIPCode"):
                    a.ClearProp("_CIPCode")
            rdCIPLabeler.AssignCIPLabels(mol)
            words = [
                "".join(
                    mol.GetAtomWithIdx(ids[j, 6 - c]).GetProp("_CIPCode")
                    for c in range(1, 6)
                )
                for j in range(size)
            ]
            assert words == network_descriptors(size, edges, flips, acetyl)
            cycles += 1
    print(
        cycles,
        "cyclic contexts including reciprocal links, side branches, and mixed epimers",
    )
    edges = [(i, (i - 1) % 7, 4) for i in range(7)]
    cd, _ = network_molecule(7, edges, (), ())
    assert Chem.MolToInchiKey(cd) == "WHGYBXFWUBPSRW-FOUAGVGXSA-N"
    assert network_descriptors(7, edges) == ["RRRSR"] * 7
    line = descriptors([(i, 4) for i in range(6)])
    assert [
        (r + 1, c + 1, old, new)
        for r, w in enumerate(line)
        for c, (old, new) in enumerate(zip(w, "RRRSR"))
        if old != new
    ] == [(1, 1, "S", "R"), (7, 3, "S", "R")]
    print("PubChem beta-cyclodextrin reconstructed; closure changes C1(1) and C3(7)")
