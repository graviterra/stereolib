"""Compare fixed-digraph auxiliary labels and deciding rules with Centres 1.0."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from figure8_geometry import hand


def write_model(row, destination):
    size = int(row["key"].split("-")[0])
    center, left, right = row["sites"]
    numbers = {"C": 6, "O": 8, "H": 1, "F": 9}
    lines = [f"a {numbers[atom]}" for atom in row["atoms"]]
    lines.extend(f"b {a} {b}" for a, b in row["bonds"])
    frames = [(center, [1, left, right, 2])]
    for arm in (left, right):
        frames.append((arm, [arm + 1, center, arm + size - 1, arm + size]))
    for site, order in frames:
        sign = hand([index + 1 for index in order], row["points16"])
        lines.append(f"f {site} {sign} " + " ".join(map(str, order)))
    destination.write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path, help="--export output from TransportedRingLigands.lean")
    parser.add_argument("lean", type=Path, help="--auxiliary output from the same replay")
    parser.add_argument("jar", type=Path, help="pinned Centres 1.0 jar")
    args = parser.parse_args()
    if hashlib.sha256(args.jar.read_bytes()).hexdigest() != "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd":
        raise ValueError("unexpected Centres jar")
    rows = [json.loads(line) for line in args.models.read_text().splitlines()]
    keys = [f"{size}-{mask:03b}" for size in range(3, 9) for mask in range(8)]
    if [row["key"] for row in rows] != keys:
        raise ValueError("expected the six ring sizes and eight geometries per size")
    sources = Path(__file__).resolve().parent
    adapters = ["CentresProbe", "CentresPublishedMetric", "CentresAuxiliaryDistance",
                "CentresOxaziridineRoot", "CentresFixedAuxiliary"]
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        models = [folder / key for key in keys]
        for row, model in zip(rows, models, strict=True):
            write_model(row, model)
        subprocess.run(["java", "-Xmx384m", "-m", "jdk.compiler/com.sun.tools.javac.Main",
                        "-cp", args.jar, "-d", folder, *(sources / f"{name}.java" for name in adapters)],
                       check=True, timeout=60)
        result = subprocess.run(["java", "-Xmx384m", "-cp", os.pathsep.join([str(folder), str(args.jar)]),
                                 "CentresFixedAuxiliary", *models], capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError(result.stderr)
    expected = args.lean.read_text().splitlines()
    actual = result.stdout.splitlines()
    if len(actual) != 8 * len(keys) or actual != expected:
        raise ValueError(f"auxiliary comparison differed: {set(actual) ^ set(expected)}")
    print(f"All {len(actual)} auxiliary labels agree. Centres verified the predicted first differing rule or tie in every case.")


if __name__ == "__main__":
    main()
