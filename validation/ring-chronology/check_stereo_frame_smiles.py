"""Verify ordinary SMILES representatives by exact frame-record round trips."""
import json
import sys
from itertools import permutations
from pathlib import Path

from rdkit import Chem, rdBase

from check_coordination_observation_fibres import LIGANDS, smiles
from check_coupled_coordination_frames import O, P6, compose, dimer_smiles
from check_tris_chelate_handedness import SITES, code, dot, scores

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_frame_key import molecular_key
from stereo_frame_smiles import representative_from_key, representative_smiles


def representative(text):
    key = molecular_key(text)
    out = representative_from_key(key)
    assert '|' not in out and not any(c.isspace() for c in out)
    assert molecular_key(out) == key and representative_smiles(out) == out
    return out


def chelates():
    by_hand = {}
    canonical_inputs = set()
    for p in permutations(range(6)):
        pairs = list(zip(p[::2], p[1::2], strict=True))
        coords = [(SITES[i], SITES[j]) for i, j in pairs]
        if any(dot(a, b) for a, b in coords):
            continue
        s = Chem.MolToSmiles(Chem.MolFromSmiles(code(pairs)))
        if s not in canonical_inputs:
            out = representative(s)
            h = scores(coords)[0]
            assert by_hand.setdefault(h, out) == out
            canonical_inputs.add(s)
    assert len(canonical_inputs) == 16 and len(set(by_hand.values())) == 2
    print("16 stable RDKit Co(en)3 SMILES reduce to two representatives:", by_hand)


def cages():
    orbits = {}
    strings = {}
    for p in P6:
        if p not in orbits:
            for g in O:
                for h in O:
                    orbits[compose(g, compose(p, h))] = p
        s = dimer_smiles(p)
        out = representative_from_key(molecular_key(s))
        assert strings.setdefault(orbits[p], out) == out
    assert len(strings) == len(set(strings.values())) == 7
    assert all(representative(s) == s for s in strings.values())
    print("720 two-center, six-bridge cage encodings yield seven double-coset representatives.")


def other_frames():
    for kind, n in (("SP", 3), ("TB", 20), ("OH", 30)):
        outputs = {representative(smiles(kind, range(len(LIGANDS[kind])), i)) for i in range(1, n+1)}
        assert len(outputs) == n
    pairs = (
        ("F[C@H](Cl)Br", "F[C@@H](Cl)Br"),
        ("F/C=C/F", "F/C=C\\F"),
        ("C/C=N/O", "C/C=N\\O"),
        ("C[S@](=O)CC", "C[S@@](=O)CC"),
        ("F/C=C/C=C/F", "F/C=C/C=C\\F"),
        ("CCCCCCCC/C=1CCCCCC\\C1", "CCCCCCCC/C=1CCCCCC/C1"),
    )
    for left, right in pairs:
        assert representative(left) != representative(right)
    for s in ("C1=C(/CCCCCCC/C2=C/CCCCCC2)CCCCCC/1", "[2H]C", "[NH2]", "[Na+].[Cl-]",
              "c1ccccc1", "[2H][C@](F)(Cl)Br", "F/C=C/F.C/C=N/O"):
        representative(s)
    print("All 53 distinct-ligand SP/TB/OH configurations, TH/DB mirror or geometry "
          "controls, virtual TH/imine slots, alkene ring closure, isotopes, fragments and radical pass.")


def invalid():
    base = json.loads(molecular_key("F/C=C/F"))
    records = ["not json", "[]", json.dumps(base)]  # last is not the canonical byte record
    base[3][0][2][0] = 10000
    records.append(json.dumps(base, separators=(',', ':')))
    for record in records:
        try:
            representative_from_key(record)
        except ValueError:
            continue
        raise AssertionError("invalid or noncanonical key accepted")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions.")
    print("RDKit", rdBase.rdkitVersion, flush=True)
    chelates()
    cages()
    other_frames()
    invalid()
