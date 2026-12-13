"""Read the compact homometric pairs back from 3D V3000 and SMILES."""

import argparse
import json
import sys
from pathlib import Path

from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import diamond_molecules as dm
from check_flexible_molecules import chart, labels, molecule
from diamond_logic import methyl_ring
from flexible_six import require
from halocycloalkane_priority import assignments
from ring_deck_geometry import positions
from ring_deck_inverse import EXAMPLES, EXTRA_24


def read_pair(m, words, output):
    adj = methyl_ring(3 * m, range(0, 3 * m, 3))
    order = list(map(sorted, adj))
    entries = {}
    canonical = set()
    backbone = None
    for bits in words:
        pts = positions(bits)
        carbons = [p.xyz() for _, h, p in sorted(pts) if not h]
        hydrogens = [p.xyz() for _, h, p in pts if h]
        parents = [i for i, h, _ in pts if h]
        require(len(carbons) == 4 * m and len(parents) == 8 * m, "formula")
        if backbone is None:
            backbone = carbons[: 3 * m]
        require(backbone == carbons[: 3 * m], "backbone moved")
        word = chart(adj, bits)
        mol = molecule(adj, word, (carbons, hydrogens, parents))
        mol.SetProp("RING_CHART", bits)
        text = dm.sdf(mol, order, word, f"C{4 * m}H{8 * m}-{bits}")
        output.write(text)
        read = Chem.MolFromMolBlock(text, removeHs=False)
        frame = dm.frame_smiles(read, order, word)
        smi = Chem.MolFromSmiles(frame["smiles"])
        canonical.add(Chem.MolToSmiles(smi))
        relabel = frame["smiles_to_carbon"]
        got = {relabel[i]: v for i, v in labels(smi).items()}
        hands = [a for b in bits for a in (b == "1", None, None)]
        ref = assignments([6, 1, 1] * m, hands)
        expected = {i: a.descriptor for i, a in enumerate(ref) if a.rule == "4b"}
        require(labels(read) == got == expected and len(got) == m, "CIP mismatch")
        entries[bits] = {**frame, "CIP": "".join(expected.values())}
    require(len(canonical) == 2, "canonical structure collision")
    require(len({row["CIP"] for row in entries.values()}) == 1, "descriptor difference")
    return entries


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, required=True)
    args = parser.parse_args()
    args.export.mkdir(parents=True, exist_ok=True)
    with (args.export / "pairs.sdf").open("x") as out:
        pairs = {n: read_pair(n, words, out) for n, words in EXAMPLES.items()}
        pairs.update(
            {tag: read_pair(24, words, out) for tag, words in EXTRA_24.items()}
        )
    print(json.dumps({"rdkit": rdBase.rdkitVersion, "pairs": pairs}, indent=2))
