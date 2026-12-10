"""Compare nesting and pooling in C=C frames bearing two signed cage trees."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

from check_boron_cage_orbits import ligand, profile
from check_two_ring_alkene_hands import stock_row


CENTRES_SHA256 = "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd"
WORDS = ("0000", "0001", "0101", "0011", "0111", "1111")


def molecule(left, right, cis, invert=False):
    """Draw Cl cis/trans to the first arm. A one bit means homogeneous rails."""
    assert len(left) == len(right) and len(left).bit_count() == 1
    spacer = "C" if len(left) > 1 else ""
    arms = [
        spacer + ligand(tuple(map(int, bits)), side ^ invert)
        for side, bits in enumerate((left, right))
    ]
    mol = Chem.MolFromSmiles(f"ClC(F)=C({arms[0]}){arms[1]}")
    axis = mol.GetBondBetweenAtoms(1, 3)
    axis.SetStereoAtoms(0, 4)
    axis.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol


def grouped_key(word):
    if len(word) == 1:
        return word
    half = len(word) // 2
    return "".join(sorted((grouped_key(word[:half]), grouped_key(word[half:])), reverse=True))


def label(left_key, right_key, cis):
    if left_key == right_key:
        return "-"
    return "Z" if (left_key > right_key) == cis else "E"


def panel():
    assert len({profile(word) for word in product("01", repeat=4)}) == len(WORDS)
    assert len({profile(word) for word in WORDS}) == len(WORDS)
    assert list(WORDS) == sorted(WORDS, key=grouped_key)
    for left, right in product(WORDS, repeat=2):
        yield left, right, True, False, False
    # The 0011/0101 row has equal leaf counts and two distinct rooted classes.
    for cis, invert, shuffle in [(False, False, False), (True, True, False),
                                 (True, False, True)]:
        yield "0011", "0101", cis, invert, shuffle
    # Whole-child exchanges, a different leaf drawing, and new atom numbers.
    yield "1100", "0011", True, True, True
    # Descending nested order now prefers the ligand with fewer homogeneous cages.
    yield "00000011", "00010101", True, False, False


def query(case):
    left, right, cis, invert, shuffle = case
    mol = molecule(left, right, cis, invert)
    order = list(range(mol.GetNumAtoms()))
    if shuffle:
        Random(5305).shuffle(order)
        mol = Chem.RenumberAtoms(mol, order)
    axis = tuple(map(order.index, (1, 3)))
    # Each mixed leaf has two RR (and two SS) histories, each homogeneous leaf none.
    # Both reference trials give the same comparison at their second donor sphere.
    mixed = (left.count("0"), right.count("0"))
    nested = (grouped_key(left), grouped_key(right))
    grouped, pooled = label(*nested, cis), label(*mixed, cis)
    frames = StringIO()
    name = f"{left}-{right}-cis{int(cis)}-inv{int(invert)}-shuffle{int(shuffle)}"
    stock_row(frames, name, mol, axis, grouped)
    rdCIPLabeler.AssignCIPLabels(mol)
    bond = mol.GetBondBetweenAtoms(*axis)
    observed = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else "-"
    assert observed == grouped, (name, grouped, observed)
    return (name, left, right, *nested, *mixed, grouped, pooled, observed), frames.getvalue()


def check_stock(job):
    command, frames = job
    result = subprocess.run(command, input="".join(frames), text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr or result.stdout)
    expected = f"Stock Centres 1.0 matched {len(frames)} supplied focus readings."
    assert result.stdout.strip() == expected
    return expected


def run(folder, jar, jobs, java, javac):
    if rdBase.rdkitVersion != "2025.09.6":
        raise ValueError(f"expected RDKit 2025.09.6, found {rdBase.rdkitVersion}")
    if jar and sha256(jar.read_bytes()).hexdigest() != CENTRES_SHA256:
        raise ValueError("Centres 1.0 distribution hash mismatch")
    if jobs < 1:
        raise ValueError("worker count must be positive")
    folder.mkdir(parents=True, exist_ok=True)
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        records = list(pool.map(query, panel()))
        rows, frames = zip(*records, strict=True)
        (folder / "stock-input.tsv").write_text("".join(frames))
        with (folder / "rankings.tsv").open("w") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(("case", "left", "right", "nested_left", "nested_right", "mixed_left",
                             "mixed_right", "grouped", "pooled", "RDKit"))
            writer.writerows(rows)
        print(f"RDKit {rdBase.rdkitVersion} matched {len(rows)} grouped predictions.", flush=True)
        if jar:
            here = Path(__file__).resolve().parent
            with TemporaryDirectory(dir=folder) as classes:
                subprocess.run([javac, "-cp", str(jar), "-d", classes,
                                str(here / "CentresProbe.java"), str(here / "MixedRingOrderOracle.java")],
                               check=True)
                command = [java, "-Xmx512m", "-cp", f"{jar}:{classes}", "MixedRingOrderOracle"]
                batches = [frames[i::jobs] for i in range(min(jobs, len(frames)))]
                logs = list(pool.map(check_stock, ((command, batch) for batch in batches)))
                (folder / "stock.log").write_text("\n".join(logs) + "\n")
                print(f"Stock Centres 1.0 matched {len(frames)} explicit bond frames.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--centres-jar", type=Path, help="pinned stock Centres 1.0 distribution")
    parser.add_argument("--jobs", type=int, default=1, help="parallel engine workers")
    parser.add_argument("--java", default="java")
    parser.add_argument("--javac", default="javac")
    args = parser.parse_args()
    run(args.folder, args.centres_jar, args.jobs, args.java, args.javac)
