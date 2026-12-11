"""Reflect every tetrahedral frame in the 729 unmarked width-three ring SMILES.

The reflection keeps the atom order and all directional bonds. Compare the full
one-based assignment vectors of each original and mirror with three readers.
"""

import argparse
import csv
import re
import subprocess
import sys
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_late_isotope_transfer import encode, labels
from rdkit import Chem, rdBase

RULE4A_TOOL = (
    Path(__file__).resolve().parents[2] / "tools/centres_rule4a_inheritance.py"
)
REFLECTION = {"R": "S", "S": "R", "r": "r", "s": "s", "E": "E", "Z": "Z"}
ROW_WORDS = ["".join(word) for word in product("012", repeat=3)]
CENSUS_SHA256 = "5d3804fe79160b3949ff62f685119fcfb12b129f8994995b5b8b642e92b743d4"


def mirror_smiles(smiles):
    # Only tetrahedral carbon tokens occur in this scaffold. Reject any other
    # @-bearing token before inverting so that stereo-class suffixes stay out.
    tokens = [token for token in re.findall(r"\[[^]]+\]", smiles) if "@" in token]
    if len(tokens) != 35 or any(
        not re.fullmatch(r"\[C@@?H?\]", token) for token in tokens
    ):
        raise ValueError(f"Unexpected tetrahedral token in {smiles}")
    if (smiles.count("/"), smiles.count("\\")) != (1, 1):
        raise ValueError(f"Missing directional bonds in {smiles}")
    return re.sub(r"@@?", lambda m: "@" if m[0] == "@@" else "@@", smiles)


def reflected_vector(vector):
    result = []
    for token in vector.split():
        site = re.fullmatch(r"(\d+)([RSrsEZ])", token)
        if site is None:
            raise ValueError(f"Unexpected descriptor token {token}")
        result.append(site[1] + REFLECTION[site[2]])
    return " ".join(result)


def rdkit_vector(smiles):
    mol = Chem.MolFromSmiles(smiles)
    if mol is None or any(
        a.GetAtomicNum() != 6 or a.GetIsotope() or a.GetAtomMapNum()
        for a in mol.GetAtoms()
    ):
        raise ValueError(f"Expected an unmarked carbon scaffold in {smiles}")
    return encode(labels(mol))


def measure(source, jar, sort_source, directory):
    if rdBase.rdkitVersion != "2025.09.6":
        raise ValueError(f"Expected RDKit 2025.09.6, found {rdBase.rdkitVersion}")
    panel = source.read_bytes()
    if sha256(panel).hexdigest() != CENSUS_SHA256:
        raise ValueError("SMILES and titles must match the recorded width-three census")
    inputs = [line.split() for line in panel.decode("utf-8").splitlines()]
    titles = [title for _, title in inputs]
    expected_titles = {f"{a}_{b}" for a, b in product(ROW_WORDS, repeat=2)}
    if len(titles) != len(expected_titles) or set(titles) != expected_titles:
        raise ValueError(
            "Expected every ordered pair of three-child class rows exactly once"
        )
    mirrored = directory / "mirrored.smi"
    output = directory / "mirror-vectors.tsv"
    protected = [source, jar, sort_source]
    for dest in (mirrored, output):
        for path in protected:
            if dest.resolve() == path.resolve() or (
                dest.exists() and path.exists() and dest.samefile(path)
            ):
                raise ValueError(f"Output {dest} aliases {path}")
        protected.append(dest)
    directory.mkdir(parents=True, exist_ok=True)
    pairs = [(title, smiles, mirror_smiles(smiles)) for smiles, title in inputs]
    mirrored.write_text("".join(f"{mirror}\t{title}\n" for title, _, mirror in pairs))
    with TemporaryDirectory() as d:
        original_input = Path(d) / "original.smi"
        original_input.write_bytes(panel)
        report = Path(d) / "centres.tsv"
        with report.open("w") as out:
            subprocess.run(
                [
                    sys.executable,
                    RULE4A_TOOL,
                    "--centres",
                    jar,
                    "--sort-source",
                    sort_source,
                    original_input,
                    mirrored,
                ],
                check=True,
                stdout=out,
            )
        with report.open(newline="") as data:
            rows = list(csv.DictReader(data, delimiter="\t"))
    if len(rows) != 2 * len(titles):
        raise ValueError("Incomplete paired Centres output")

    errors = Counter()
    counts = {reader: Counter() for reader in ("rdkit", "stock", "inherited")}
    with output.open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(("model", "reader", "original", "mirror", "equivariant"))
        for i, (title, original, mirror) in enumerate(pairs):
            a, b = rows[i], rows[i + len(titles)]
            if any(
                (row["title"], int(row["record_index"])) != (title, i) for row in (a, b)
            ):
                raise ValueError(f"Misaligned Centres output for {title}")
            for reader, totals in counts.items():
                if reader == "rdkit":
                    before, after = rdkit_vector(original), rdkit_vector(mirror)
                else:
                    before, after = a[reader], b[reader]
                passed = reflected_vector(before) == after
                writer.writerow((title, reader, before, after, int(passed)))
                totals.update(token[-1] for token in before.split())
                errors[reader] += int(not passed)
    for reader, counts_for_reader in counts.items():
        print(
            f"{reader}: {len(titles)} pairs; descriptor counts {dict(sorted(counts_for_reader.items()))}; "
            f"{errors[reader]} failed pairs"
        )
    if any(errors.values()):
        raise ValueError(f"Mirror control failures recorded in {output}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("smiles", type=Path)
    cli.add_argument("--centres", required=True, type=Path)
    cli.add_argument("--sort-source", required=True, type=Path)
    cli.add_argument("--output-dir", required=True, type=Path)
    args = cli.parse_args()
    measure(args.smiles, args.centres, args.sort_source, args.output_dir)
