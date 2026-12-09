"""Read the complete marked-PL key on the deposited saturated diether family.

For other structures of this constitution the tuple is only an invariant.
It does not prove membership of one of the four certified bare embeddings.
"""

import argparse
from collections import Counter
from functools import lru_cache
import gzip
from pathlib import Path
import random

from rdkit import Chem
from check_diether_affine_meridians import observations
from check_diether_hydrogenation import HUBS, labels, sign
from check_diether_stereo_orbits import PACKET, constitutional
from check_alkene_ring_linking import mirror

OUT = PACKET.parent.parent / "diether-complete-names" / "registrations.tsv"


@lru_cache(maxsize=1)
def template():
    with gzip.open(PACKET, "rb") as f:
        return constitutional(next(Chem.ForwardSDMolSupplier(f, removeHs=False)))


def key(m):
    g = Chem.RemoveHs(m)
    ref = template()
    if g.GetNumAtoms() != ref.GetNumAtoms() or g.GetNumBonds() != ref.GetNumBonds():
        raise ValueError("constitution outside diether atlas")
    maps = g.GetSubstructMatches(ref, useChirality=False, uniquify=False, maxMatches=3)
    if len(maps) != 2:
        raise ValueError("wrong diether constitution")
    if Chem.MolToSmiles(constitutional(g)) != Chem.MolToSmiles(ref):
        raise ValueError("wrong labelled constitution")
    v = Chem.RenumberAtoms(g, maps[0])
    sites = labels(v)
    if set(sites) != set(HUBS) or not set(sites.values()) <= {"R", "S"}:
        raise ValueError("missing or additional stereocentres")
    word = "".join(sites[h] for h in HUBS)
    mu = sign(v)
    if mu == 0:
        return ("unlink", min(word, word[::-1]))
    if mu not in (-1, 1):
        raise ValueError("outside admitted coordinate family")
    # Try several regular views, preserving strict failure if none certify.
    for view in ((-1, 1, 2), (0, -2, 1), (1, 1, 3), (-2, 1, 3), (3, 5, 11)):
        try:
            probe = observations(v, view)[:2]
        except AssertionError:
            continue
        break
    else:
        raise ValueError("no certified regular meridian projection")
    if mu < 0 and probe in ((100, 100), (0, 0)):
        return ("negative/100" if probe[0] else "negative/0", min(word, word[::-1]))
    if mu > 0 and probe in ((100, 0), (0, 100)):
        return ("positive", word if probe[0] == 100 else word[::-1])
    raise ValueError("meridian counts outside admitted family")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write-table", action="store_true")
    p.add_argument("--sdf", type=Path)
    args = p.parse_args()
    if args.sdf:
        print(
            "Invariant (complete on certified atlas only):",
            key(Chem.SDMolSupplier(str(args.sdf), removeHs=False)[0]),
        )
        return
    partners = {}
    original = Counter()
    both = Counter()
    lines = [
        "source\tinput_R_S\treflected\tspatial_state\tlocal_word\tmirror_state\tmirror_word\tstandard_inchikey"
    ]
    with gzip.open(PACKET, "rb") as stream:
        for row in Chem.ForwardSDMolSupplier(stream, removeHs=False):
            k = key(row)
            other = mirror(row)
            km = key(other)
            original[k] += 1
            for i, m, x, y in ((0, row, k, km), (1, other, km, k)):
                assert partners.setdefault(x, y) == y
                both[x] += 1
                lines.append(
                    "\t".join(
                        [
                            row.GetProp("ParentState"),
                            row.GetProp("OrderedCIP"),
                            str(i),
                            *x,
                            *y,
                            Chem.MolToInchiKey(m),
                        ]
                    )
                )
            if row.GetProp("OrderedCIP") in ("RRRS", "RRRR"):
                perm = list(range(row.GetNumAtoms()))
                random.Random(12071).shuffle(perm)
                assert (
                    key(Chem.RenumberAtoms(row, perm)) == k
                    and key(Chem.RenumberAtoms(other, perm)) == km
                )
    assert len(original) == 36 and len(both) == 46
    assert all(partners[partners[x]] == x for x in both)
    achiral = [x for x, y in partners.items() if x == y]
    assert len(achiral) == 6 and Counter(n for n, w in achiral) == {
        "positive": 4,
        "unlink": 2,
    }
    assert Counter(n for n, w in both) == {
        "negative/100": 10,
        "negative/0": 10,
        "positive": 16,
        "unlink": 10,
    }
    table = "\n".join(lines) + "\n"
    if args.write_table:
        OUT.write_text(table)
    else:
        assert OUT.read_text() == table
    print(
        "48 originals -> 36 classes. With mirrors: 46 classes, six self-mirror and 20 enantiomer pairs."
    )


if __name__ == "__main__":
    main()
