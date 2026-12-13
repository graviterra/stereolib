"""Independent ordered tensor, atom transfer and invalid-input controls.

Use RDKit to check stereochemical matches after atom renumbering. For a
chain and a cyclic triene, expand the group-averaged iid laws explicitly
on ordered indexed tuples, without using overlap moments or graph search
in the oracle. No precomputed fixtures or external evidence are needed.
"""

import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from stereo_graph_law import compare


def _mol(smiles):
    m = Chem.MolFromSmiles(smiles)
    assert m is not None, smiles
    return m


def _reject(*args, **kwargs):
    try:
        compare(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError("accepted invalid input or truncated group")


def _files(path):
    rng = Random(38)
    for s in (
        "C/C=C/C",
        "C/C=C(\\CC)C",
        "C/C=C\\C",
        "C1/C=C/CCCCCC1",
        "C1/C=C/CCC/C=C/CCC1",
        "C1/C(CCC)=C(/CC)CCCCCCC1",
        "C/C=C/C=C/C",
        "C/C=C/C=C\\C",
    ):
        m = _mol(s)
        for v3000 in (False, True):
            block = Chem.MolToMolBlock(m, forceV3000=v3000)
            record = block + ">  <weight>\n999\n\n$$$$\n"
            path.write_text(record * 2, encoding="ascii")
            result = compare([m], path, [1], [2, 1])
            assert result["map"] and result["right_states"] == 1
            for bad in (
                record + "X\n",
                record[:-5],
                record[:-5] + record,
                record + "$$$$\n",
                block + "trailing junk\n$$$$\n",
            ):
                path.write_text(bad, encoding="ascii")
                _reject([m], path)
        for _ in range(12):
            order = list(range(m.GetNumAtoms()))
            rng.shuffle(order)
            target = Chem.RenumberAtoms(m, order)
            result = compare([m], [target])
            assert result["map"] in target.GetSubstructMatches(
                m, uniquify=False, useChirality=True
            )
    # Wavy or wedged bonds and degenerate drawings are outside the input domain.
    block = Chem.MolToMolBlock(_mol("C/C=C/C"))
    lines = block.splitlines(keepends=True)
    lines[4] = lines[5]
    for bad in (
        "".join(lines),
        block.replace("  1  2  1  0", "  1  2  1  4"),
        block.replace("  1  2  1  0", "  1  2  1  1"),
    ):
        assert bad != block
        path.write_text(bad + "$$$$\n", encoding="ascii")
        _reject(path, path)
    print("16 cyclic or acyclic V2000/V3000 replays and 96 atom renumberings.")


def _controls():
    for s in (
        "CC=CC",
        "C1=CCCCC1",
        "C/C=C/F",
        "CC.C",
        "[13CH4]",
        "CC=C=C",
        "CC(C)=C(C)C",
        "C[C@H](CC)CCC",
        "CC(CC)CCC",
        "c1ccccc1",
        "[CH3]",
        "[CH3:1]C",
        "[CH3+]",
    ):
        m = _mol(s)
        _reject([m], [m])
    # Force a stereo tag onto a double bond with identical methyl ligands.
    fake = _mol("CC=C(C)C")
    db = fake.GetBondWithIdx(1)
    db.SetStereoAtoms(0, 3)
    db.SetStereo(Chem.BondStereo.STEREOCIS)
    _reject([fake], [fake])
    e, z = map(_mol, ["C/C=C/C", "C/C=C\\C"])
    for weights in ([0], [-1], [1, 2], [], [1.5], [True]):
        _reject([e], [e], weights)
    _reject([e], [e], max_maps=1)
    assert compare([e], [e], max_maps=2)["map_count"] == 2
    _reject([], [e])
    _reject([None], [e])
    _reject([_mol("CCCC")], [_mol("C1CCC1")])
    _reject([e], [_mol("CCCC")])
    _reject([e, _mol("CCCC")], [e])
    _reject([_mol("CC(C)C")], [_mol("CCCC")])
    assert compare([e, z, z], [z, e], [1, 2, 1], [9, 3])["map"]
    assert compare([e], [z])["squared_tensor_distance"] == "2"
    print("Rejected unsupported, incomplete, inconsistent and over-limit inputs.")


def _ports():
    """A change of reference at just one end must reverse the local bit."""
    m = _mol("C/C=C(\\CC)C")
    other = Chem.Mol(m)
    bond = other.GetBondWithIdx(1)
    ref, old = bond.GetStereoAtoms()
    assert old in (3, 5)
    bond.SetStereoAtoms(ref, 8 - old)
    was_cis = bond.GetStereo() in (Chem.BondStereo.STEREOZ, Chem.BondStereo.STEREOCIS)
    cis, trans = Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS
    bond.SetStereo(trans if was_cis else cis)
    answer = compare([m, other], [m])
    assert answer["left_states"] == 1 and answer["map"] == tuple(range(6))
    bond.SetStereo(cis if was_cis else trans)
    assert compare([m], [other])["squared_tensor_distance"] == "2"


def _tensor(weights, actions, k):
    """Each common action is chosen once, outside the product over draws."""
    den = len(actions) * sum(weights) ** k
    return [
        Fraction(sum(prod(weights[g[j]] for j in t) for g in actions), den)
        for t in product(range(len(weights)), repeat=k)
    ]


def _distance(a, b, actions, k):
    x, y = (_tensor(weights, actions, k) for weights in (a, b))
    assert sum(x) == sum(y) == 1
    return sum((p - q) ** 2 for p, q in zip(x, y, strict=True))


def _chains():
    # Two C=C positions. End reversal exchanges EZ with ZE.
    rng = Random(510)
    chain = [
        _mol("C/C=C" + "/\\"[a] + "C=C" + "/\\"[a ^ b] + "C")
        for a, b in product(range(2), repeat=2)
    ]
    actions = [(0, 1, 2, 3), (0, 2, 1, 3)]
    seen = Counter()
    for _ in range(240):
        a, b = ([rng.randrange(1, 4) for _ in range(4)] for _ in range(2))
        order = list(range(6))
        rng.shuffle(order)
        target = [Chem.RenumberAtoms(m, order) for m in chain]
        answer = compare(chain, target, a, b)
        assert answer["map_count"] == 2
        seen[answer["first_difference"]] += 1
        for k in (1, 2):
            delta = _distance(a, b, actions, k)
            if delta:
                assert answer["map"] is None and answer["first_difference"] == k
                assert Fraction(answer["squared_tensor_distance"]) == delta
                break
        else:
            assert answer["first_difference"] is None
            assert any(
                all(
                    a[i] * sum(b) == b[j] * sum(a)
                    and answer["map"]
                    in target[j].GetSubstructMatches(
                        chain[i], uniquify=False, useChirality=True
                    )
                    for i, j in enumerate(g)
                )
                for g in actions
            )
    assert set(seen) == {None, 1, 2}
    print("Diene pairs by first difference (None means one common map)", dict(seen))


def _ring():
    # Three equally spaced alkenes on a fifteen-membered cycle, one cis.
    ring = [
        _mol("C1" + "".join("/C=C" + "/\\"[k] + "CCC" for k in w)[:-1] + "1")
        for w in ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    ]
    weights = [1, 4, 4], [2, 2, 5]
    actions = list(permutations(range(3)))
    answer = compare(ring, ring, *weights)
    assert answer["first_difference"] == 3 and answer["map_count"] == 6
    gaps = [_distance(*weights, actions, k) for k in range(1, 4)]
    assert gaps == [0, 0, Fraction(8, 19683)]
    assert Fraction(answer["squared_tensor_distance"]) == gaps[-1]
    print("Cyclic triene: six maps, first difference 3, squared distance", gaps[-1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("RDKit", rdBase.rdkitVersion)
    (ROOT / "tmp").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / "tmp") as scratch:
        _files(Path(scratch) / "control.sdf")
    _controls()
    _ports()
    _chains()
    _ring()
