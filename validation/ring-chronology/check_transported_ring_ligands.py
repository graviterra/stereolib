"""Compare every model exported by TransportedRingLigands.lean with Jmol 14.29.17."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("models", "jar", "sources"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    if digest(args.jar) != "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07":
        raise ValueError("unexpected Jmol binary")
    if digest(args.sources) != "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9":
        raise ValueError("unexpected Jmol source jar")
    models = [json.loads(line) for line in args.models.read_text().splitlines()]
    keys = {f"{size}-{mask:03b}" for size in range(3, 9) for mask in range(8)}
    if len(models) != len(keys) or {row["key"] for row in models} != keys:
        raise ValueError("incomplete geometry panel")
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        commands = []
        for row in models:
            key, atoms, bonds = row["key"], row["atoms"], row["bonds"]
            lines = [key, "  TetraStereo     3D", "", f"{len(atoms):3}{len(bonds):3}  0  0  0  0            999 V2000"]
            for atom, xyz in zip(atoms, row["points16"], strict=True):
                lines.append("".join(f"{v/16:10.4f}" for v in xyz) + f" {atom:<3} 0  0  0  0  0  0  0  0  0  0  0  0")
            lines.extend(f"{a+1:3}{b+1:3}  1  0  0  0  0" for a, b in bonds)
            file = folder / f"{key}.mol"
            file.write_text("\n".join([*lines, "M  END", ""]))
            sites = ' + "|" + '.join(f"{{atomno={v+1}}}.chirality" for v in row["sites"])
            commands.extend([f'load "{file}"', "calculate chirality", f'print "ROW {key} " + {sites}'])
        script = folder / "check.spt"
        script.write_text("\n".join(commands)+"\n")
        source = folder / "org/openscience/jmol/app/JmolData.java"
        source.parent.mkdir(parents=True)
        with zipfile.ZipFile(args.sources) as jar:
            source.write_bytes(jar.read("org/openscience/jmol/app/JmolData.java"))
        result = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(args.jar.resolve()),
                                 str(source), "-nos", str(script)], capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError(result.stderr + result.stdout[-500:])
    rows = re.findall(r"^ROW (\S+) (\w*)\|(\w*)\|(\w*)$", result.stdout, re.M)
    expected = [(row["key"], *row["expected"]) for row in models]
    if rows != expected:
        raise ValueError(f"Jmol disagreement: {set(expected)-set(rows)} (observed {set(rows)-set(expected)})")
    for key, center, left, right in rows:
        print(f"{key} [{center}] {left} {right}")
    print(f"{len(rows)} central descriptors and {2*len(rows)} donor hands agree")


if __name__ == "__main__":
    main()
