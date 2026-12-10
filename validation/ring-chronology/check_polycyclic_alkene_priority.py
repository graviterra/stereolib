"""Exercise the compressed fresh-root reader against separate physical comparisons."""

import sys
from pathlib import Path
from random import Random

from check_alkene_tetrahedral_transfer import difference, rows
from check_polycycle_methyl_counterexample import counterexample, ring_geometries
from rdkit import Chem, rdBase

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from polycyclic_alkene_priority import StateLimitError, read


def fixture(line):
    name, z, edges, left, right = line.split("\t")
    g = Chem.RWMol()
    for e in z.split(","):
        g.AddAtom(Chem.Atom(int(e)))
    for edge in edges.split(","):
        a, b, t = map(int, edge.split(":"))
        bond_types = {
            1: Chem.BondType.SINGLE,
            2: Chem.BondType.DOUBLE,
            3: Chem.BondType.TRIPLE,
        }
        g.AddBond(a, b, bond_types[t])
    m = g.GetMol()
    Chem.SanitizeMol(m)
    return name, m, [tuple(map(int, end.split(":"))) for end in (left, right)]


def insert_cycles(m, ends, k):
    g = Chem.RWMol(m)
    for v in ends:
        last = 0
        g.RemoveBond(0, v)
        for _ in range(k):
            a, b, c, d = [g.AddAtom(Chem.Atom(6)) for _ in range(4)]
            for x, y in ((last, a), (a, b), (a, c), (c, d), (d, b)):
                g.AddBond(x, y, Chem.BondType.SINGLE)
            last = b
        g.AddBond(last, v, Chem.BondType.SINGLE)
    result = g.GetMol()
    Chem.SanitizeMol(result)
    return result


def atom_check(m):
    h = Chem.AddHs(m)
    result = read(m)
    for e in result.ends:
        (a, b) = e.ligands
        diff, sphere = difference(rows(h, e.atom, a), rows(h, e.atom, b))
        if diff:
            assert (e.rule, e.sphere, e.senior) == ("1a", sphere, a if diff > 0 else b)
        else:
            assert e.rule != "1a"
    return result


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    rng = Random(52080)
    tsv = ROOT / "docs/papers/polycyclic-alkene-recovery/centres-fixtures.tsv"
    records = [fixture(row) for row in tsv.read_text().splitlines()]
    for name, m, expected in records:
        for rep in range(2):
            order = list(range(m.GetNumAtoms()))
            if rep:
                rng.shuffle(order)
            obs = read(Chem.RenumberAtoms(m, order))
            for e, (f, _, __, a, b) in zip(obs.ends, expected, strict=True):
                assert order[e.atom] == f and order[e.senior] == b
                assert e.rule == ("Centres-1b" if a < 0 else "1a")
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "48 stock-Centres fixtures in two atom numberings passed",
    )
    for k in (*range(13), 20):
        for control in (True, False):
            m, arms = counterexample(k, control)
            r = atom_check(m)
            e = r.ends[0]
            assert (e.senior, e.sphere) == (arms[1], k + (2 if control else 5))
            limit = max(t.states for t in r.ends)
            assert read(m, limit) == r
            try:
                read(m, limit - 1)
            except StateLimitError:
                pass
            else:
                raise AssertionError("missing budget rejection")
            if k == 4 and not control:
                assert [
                    read(Chem.MolFromSmiles(x)).descriptor
                    for x in ring_geometries(m, arms[0])
                ] == ["E", "Z"]
    print(
        "28 rank-two structures, both geometry readings and exact per-endpoint budgets passed"
    )
    _, base, _ = records[0]
    for k in (0, 1, 2, 5, 16, 32, 64, 128):
        g = insert_cycles(base, (4, 5), k)
        out = read(g)
        left = out.ends[0]
        assert (
            left.senior == left.ligands[0]
            and left.rule == "Centres-1b"
            and left.sphere == 7 + 2 * k
        )
        assert left.unfolded_occurrences == 174 * 2**k - 40
        assert left.states < 40 * k + 140
        print(
            "cycles per arm",
            k,
            "physical atoms with H",
            Chem.AddHs(g).GetNumAtoms(),
            "sphere",
            left.sphere,
            "states",
            left.states,
            "unfolded occurrences",
            left.unfolded_occurrences,
        )
    for smi in ("C1=C2CC1C2", "C1=C2CCC1CC2", "FC(Cl)=C(C)C"):
        assert any(e.senior is None for e in read(Chem.MolFromSmiles(smi)).ends)
    for smi in ("c1ccccc1", "C1=CC=CCC1", "C1CC1", "C=C.C", "O=[S]1(=O)CC=CC1"):
        try:
            read(Chem.MolFromSmiles(smi))
        except ValueError:
            continue
        raise AssertionError(smi)
    # A non-Rule-1a centre supporting an E/Z assignment from a specified physical carrier pair.
    g = Chem.Mol(base)
    bond = g.GetBondBetweenAtoms(0, 1)
    bond.SetStereoAtoms(4, 3)
    for geometry, code in (
        (Chem.BondStereo.STEREOCIS, "Z"),
        (Chem.BondStereo.STEREOTRANS, "E"),
    ):
        bond.SetStereo(geometry)
        assert read(g).descriptor == code


if __name__ == "__main__":
    main()
