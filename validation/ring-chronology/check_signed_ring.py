"""Round-trip assigned carbon ring signs, including two legacy writer regressions."""

import argparse
import sys
from ast import literal_eval
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from odd_correlations import ring_smiles
from signed_ring import canonical, complement, read_word, write_word
from stereo_frame_key import molecular_key


def flips(m, text):
    """Align every output tetrahedron to its input neighbours before comparing signs."""
    order = literal_eval(m.GetProp("_smilesAtomOutputOrder"))
    parse = Chem.SmilesParserParams()
    parse.sanitize = False
    restored = Chem.MolFromSmiles(text, parse)
    count = 0
    for atom in restored.GetAtoms():
        if atom.GetAtomicNum() != 6:
            continue
        initial = m.GetAtomWithIdx(order[atom.GetIdx()])
        ports = [z.GetIdx() for z in initial.GetNeighbors()]
        perm = [ports.index(order[z.GetIdx()]) for z in atom.GetNeighbors()]
        odd = sum(x > y for i, x in enumerate(perm) for y in perm[i + 1 :]) % 2
        count += (atom.GetChiralTag() != initial.GetChiralTag()) ^ odd
    return count


def without_relative(m):
    copy = Chem.Mol(m)
    for atom in copy.GetAtoms():
        atom.ClearProp("_ringStereoAtoms")
    return copy


def regressions(folder, write):
    for word, use_canonical in [("001011", False), ("000011001", True)]:
        name = "canonical" if use_canonical else "traversal"
        records = {}
        for label, w in [("input", word), ("opposite", complement(word))]:
            s = ring_smiles(w)
            m = Chem.MolFromSmiles(s)
            out = Chem.MolToSmiles(m, canonical=use_canonical)
            records[label] = s
            records[label + "-serialized"] = out
            records[label + "-checked"] = write_word(read_word(s))
            print(name, label, "inversions", flips(m, out), "of", len(word))
            assert molecular_key(s) == molecular_key(records[label + "-checked"])
        assert molecular_key(records["input"]) != molecular_key(records["opposite"])
        assert molecular_key(records["input-serialized"]) == molecular_key(
            records["opposite"]
        )
        if not use_canonical:
            assert records["input-serialized"] == records["opposite-serialized"]
        else:
            assert records["input-serialized"] == records["opposite"]
        location = folder / ("writer-" + name)
        if write:
            location.mkdir(exist_ok=True, parents=True)
        for label, s in records.items():
            path = location / (label + ".smi")
            if write:
                path.write_text(s + "\n", encoding="ascii")
            assert path.read_text() == s + "\n"


def audit(limit):
    changed = Counter()
    rooted = Counter()
    for n in range(3, limit + 1):
        classes = defaultdict(set)
        chiral = 0
        outcomes = Counter()
        inverse = {}
        for word in map("".join, product("01", repeat=n)):
            s = ring_smiles(word)
            k = canonical(word)
            mirror = canonical(complement(word))
            assert canonical(read_word(s)) == k
            m = Chem.MolFromSmiles(s)
            control = without_relative(m)
            fixed = write_word(word)
            if n <= 9:
                key = molecular_key(s)
                classes[k].add(key)
                assert inverse.setdefault(key, k) == k
                assert molecular_key(fixed) == key
            if n <= 6:
                for r in range(2 * n):
                    t = Chem.MolToSmiles(m, canonical=False, rootedAtAtom=r)
                    count = flips(m, t)
                    assert count in (0, n)
                    rooted["traversals", n] += 1
                    rooted["all-flipped", n] += int(count > 0)
                    z = canonical(read_word(t))
                    assert z == (mirror if count else k)
                    rooted["changed", n] += int(k != z)
                    good = Chem.MolToSmiles(control, canonical=False, rootedAtAtom=r)
                    assert canonical(read_word(good)) == k and not flips(control, good)
            if k == mirror:
                continue
            chiral += 1
            for c, mode in [(True, "canonical"), (False, "traversal")]:
                txt = Chem.MolToSmiles(m, canonical=c)
                d = canonical(read_word(txt))
                assert d in (k, mirror)
                if d != k:
                    changed[n, mode] += 1
                    assert flips(m, txt) == n
                    if n <= 9:
                        assert molecular_key(txt) == molecular_key(
                            ring_smiles(complement(word))
                        )
                outcomes[mode] += int(d != k)
                good = Chem.MolToSmiles(control, canonical=c)
                assert canonical(read_word(good)) == k
        if n <= 9:
            assert all(len(z) == 1 for z in classes.values())
        if n == 6:
            assert len(classes) == 9
        print("n", n, "chiral inputs", chiral, "sent to mirror", dict(outcomes))
        assert outcomes["traversal"] * 2 == chiral
    print("All roots through six", sorted(rooted.items()))
    assert not any(changed[n, "canonical"] for n in range(3, 9))
    assert changed[9, "canonical"] == 18
    assert [rooted[row, 6] for row in ("traversals", "all-flipped", "changed")] == [
        768,
        384,
        72,
    ]
    base = ring_smiles("001011")
    assert read_word(base) == read_word(base.replace("[C@@H]", "[C@@H:42]", 1))
    overflow = [
        base.replace("[C@@H]", token, 1)
        for token in ("[65536C@@H]", "[C@@H257]", "[C@@H+256]", "[C@@H-256]")
    ]
    for s in ("CCC", "C1CC1", "[13CH3]C", "FC1C(F)C1F", base + ".F", *overflow):
        try:
            read_word(s)
        except ValueError:
            continue
        raise AssertionError(s)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("chemistry", type=Path)
    p.add_argument("--write", action="store_true")
    p.add_argument("--limit", type=int, default=9)
    args = p.parse_args()
    if not __debug__ or args.limit < 9:
        p.error("requires assertions and a limit of at least nine")
    print("RDKit", rdBase.rdkitVersion)
    old = Chem.GetUseLegacyStereoPerception()
    try:
        Chem.SetUseLegacyStereoPerception(True)
        regressions(args.chemistry, args.write)
        audit(args.limit)
    finally:
        Chem.SetUseLegacyStereoPerception(old)
