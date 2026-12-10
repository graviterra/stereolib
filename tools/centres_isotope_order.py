"""Compare physical ligands through Rules 1a, 1b and 2 in the stock Centres 1.0 release.

Set CENTRES_JAR or pass --centres-jar with the executable release jar. A JDK
with Java 17 or later runs the repository's fresh-root comparison adapter.
Atom indices start at zero, with implicit hydrogens appended. A positive sign
selects the first supplied carrier, a negative sign selects the second, and
zero denotes a tie through the indicated stage.
"""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from rdkit import Chem

from alkene_rule1a_reporter import _alkene_ports, _carrier_atoms, from_smiles
from neutral_mancude import _localized


JAR_SHA256 = "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd"
SOURCE_DIR = Path(__file__).resolve().parents[1] / "validation" / "ring-chronology"
SOURCES = ("CentresProbe.java", "SharedIsotopePriorities.java", "IsotopeStageOracle.java",
           "FreshIsotopeOrder.java")


@dataclass(frozen=True)
class StageOrder:
    """Signs in the supplied carrier order, before and after adding Rule 2."""

    before: int
    after: int


def _query(mol, focus, ports):
    # Localize aromatic spectators as well: the stock global mancude pass sees
    # every component. Chem.AddHs appends atoms/bonds to the supplied table.
    explicit = Chem.AddHs(_localized(mol))
    ports = tuple(ports)
    _carrier_atoms(explicit, focus, ports, carbon_root=False)
    atoms = ",".join(f"{a.GetAtomicNum()}:{a.GetIsotope()}" for a in explicit.GetAtoms())
    bonds = ",".join(f"{b.GetBeginAtomIdx()}:{b.GetEndAtomIdx()}:{int(b.GetBondTypeAsDouble())}"
                     for b in explicit.GetBonds())
    return f"{atoms}\t{bonds}\t{focus}:{ports[0]}:{ports[1]}\n"


def compare_many(cases, *, centres_jar=None):
    """Read (molecule, focus, ordered ports) triples in a single stock JVM."""
    queries = [_query(*case) for case in cases]
    if not queries:
        return []
    jar = centres_jar or os.environ.get("CENTRES_JAR")
    if not jar:
        raise ValueError("Provide the Centres 1.0 executable jar with --centres-jar or CENTRES_JAR")
    try:
        contents = Path(jar).read_bytes()
    except OSError as exc:
        raise ValueError(f"Cannot read the Centres jar: {exc}") from exc
    if sha256(contents).hexdigest() != JAR_SHA256:
        raise ValueError(f"Expected the Centres 1.0 executable jar with SHA-256 {JAR_SHA256}")

    with TemporaryDirectory(prefix="fresh-centres-") as temp:
        work = Path(temp)
        # Compile and run against the very bytes checked above.
        (work / "centres.jar").write_bytes(contents)
        classpath = os.pathsep.join((".", "centres.jar"))
        env = {k: v for k, v in os.environ.items()
               if k not in {"JDK_JAVA_OPTIONS", "JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "CLASSPATH"}}
        java = ["java", "-Xmx256m"]
        try:
            subprocess.run([*java, "-m", "jdk.compiler/com.sun.tools.javac.Main",
                            "-proc:none", "-cp", "centres.jar", "-d", ".",
                            *(str(SOURCE_DIR / name) for name in SOURCES)],
                           cwd=work, env=env, check=True, capture_output=True, text=True)
            result = subprocess.run([*java, "-cp", classpath, "FreshIsotopeOrder"],
                                    input="".join(queries), cwd=work, env=env,
                                    check=True, capture_output=True, text=True)
        except OSError as exc:
            raise ValueError(f"Cannot launch the fresh Centres comparison: {exc}") from exc
        except subprocess.CalledProcessError as exc:
            raise ValueError(f"Fresh Centres comparison failed: {(exc.stderr or exc.stdout).strip()}") from exc

    signs = {"-1", "0", "1"}
    rows = [line.split("\t") for line in result.stdout.splitlines()]
    if len(rows) != len(queries) or any(len(row) != 2 or not signs.issuperset(row) for row in rows):
        raise ValueError("Unexpected output from the fresh Centres comparison")
    return [StageOrder(int(before), int(after)) for before, after in rows]


def compare_carriers(mol, focus, ports, *, centres_jar=None):
    """Read two singly bonded ports in the validated neutral connection table."""
    return compare_many([(mol, focus, ports)], centres_jar=centres_jar)[0]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    parser.add_argument("--end", type=int, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--ports", type=int, nargs=2, metavar=("A", "B"))
    mode.add_argument("--bond", type=int)
    parser.add_argument("--centres-jar", type=Path)
    args = parser.parse_args()
    try:
        mol = from_smiles(args.smiles)
        ports = args.ports
        if ports is None:
            ports = _alkene_ports(Chem.AddHs(_localized(mol)), args.bond, args.end)
        result = compare_carriers(mol, args.end, ports, centres_jar=args.centres_jar)
    except ValueError as exc:
        parser.error(str(exc))
    print("ports", *ports, "through_1b", result.before, "through_2", result.after)
