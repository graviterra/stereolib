"""Independently assign the central carbon of the 128 exported four-ring models."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_figure14_regeneration import LAUNCHER, REPLAY, pinned
from check_rule3_terminal_pair import render


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("models", type=Path)
    args = parser.parse_args()
    models = [json.loads(line) for line in args.models.read_text().splitlines()]
    if [row["key"] for row in models] != list(range(128)):
        raise ValueError("expected all 128 coordinate configurations in mask order")
    jar = pinned(REPLAY / "jmol.jar", "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07")
    sources = pinned(REPLAY / "sources.jar", "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        launcher = directory / LAUNCHER
        launcher.parent.mkdir(parents=True)
        with ZipFile(sources) as archive:
            launcher.write_bytes(archive.read(LAUNCHER))
        commands = []
        for row in models:
            mask = row["key"]
            points = [[v / 16 for v in point] for point in row["points16"]]
            (directory / f"{mask}.mol").write_text(render(row["atoms"], points, row["bonds"], []))
            commands.extend([f'load "{mask}.mol"', "calculate chirality",
                             f'print "CENTRAL {mask} [" + {{atomno=1}}.chirality + "," + {{atomno=1}}.ciprule + "]"'])
        (directory / "read.spt").write_text("\n".join(commands) + "\n")
        result = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar),
                                 str(launcher), "-nos", "read.spt"], cwd=directory,
                                capture_output=True, text=True, timeout=180, check=True)
    actual = re.findall(r"^CENTRAL (\d+) \[(\w*),(\w*)\]$", result.stdout, re.MULTILINE)
    if [int(key) for key, _, _ in actual] != list(range(128)):
        raise RuntimeError("incomplete Jmol output")
    mismatches = []
    for row, (_, label, rule) in zip(models, actual, strict=True):
        prediction = (row["expected"], "" if row["rule"] == "tie" else row["rule"])
        if (label, rule) != prediction:
            mismatches.append((row["key"], prediction, (label, rule)))
    if mismatches:
        raise ValueError(f"{len(mismatches)} disagreements (mask, predicted, Jmol): {mismatches}")
    print("128 central assignments and deciding rules agree with Jmol 14.29.17.")
    print(dict(Counter(label or "unassigned" for _, label, _ in actual)))
    print(dict(Counter(rule or "tie" for _, _, rule in actual)))


if __name__ == "__main__":
    main()
