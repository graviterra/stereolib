"""Compare every queried fork and oxirane tip in the exported depth panel with Jmol."""
import argparse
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
    keys = [f"{d}-{flip}{mirror}" for d in range(1, 5) for flip in range(2) for mirror in range(2)]
    if [m["key"] for m in models] != keys:
        raise ValueError("expected four depths, with both terminal configurations and their mirrors")
    jar = pinned(REPLAY / "jmol.jar", "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07")
    sources = pinned(REPLAY / "sources.jar", "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        launcher = directory / LAUNCHER
        launcher.parent.mkdir(parents=True)
        with ZipFile(sources) as archive:
            launcher.write_bytes(archive.read(LAUNCHER))
        commands = []
        expected = []
        for m in models:
            key = m["key"]
            depth = int(key.split("-")[0])
            if len(m["sites"]) != depth + 2**depth or len(set(m["sites"])) != len(m["sites"]):
                raise ValueError(f"incorrect site inventory in {key}")
            points = [[v / 64 for v in point] for point in m["points64"]]
            (directory / f"{key}.mol").write_text(render(m["atoms"], points, m["bonds"], []))
            commands.extend([f'load "{key}.mol"', "calculate chirality"])
            for atom, label in zip(m["sites"], m["expected"], strict=True):
                commands.append(f'print "SITE {key} {atom} [" + {{atomno={atom+1}}}.chirality + "]"')
                expected.append((key, str(atom), label))
        (directory / "read.spt").write_text("\n".join(commands) + "\n")
        run = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar),
                              str(launcher), "-nos", "read.spt"], cwd=directory, text=True,
                             capture_output=True, timeout=180, check=True)
    actual = re.findall(r"^SITE (\S+) (\d+) \[(\w*)\]$", run.stdout, re.MULTILINE)
    if len(actual) != len(expected):
        raise ValueError(f"expected {len(expected)} site readings, received {len(actual)}")
    mismatches = [(x, y) for x, y in zip(expected, actual, strict=True) if x != y]
    if mismatches:
        raise ValueError(f"{len(mismatches)} disagreements (predicted, Jmol): {mismatches}")
    print(f"Jmol 14.29.17 agrees on {len(actual)} site readings in {len(models)} models.")


if __name__ == "__main__":
    main()
