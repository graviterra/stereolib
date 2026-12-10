"""Replay a one-alkene-per-record panel with and without an endpoint-rule trace.

Use --classpath for the compiled MixedRingOrderOracle, stock Centres core, and
Guava. Supply the pinned stock Sp2Bond.java with --sp2-source. The output gives
case ID, the two endpoint rule indices translated into sequence-rule names,
and the bond label. An unassigned bond has three '-' values.
"""

import argparse
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

SHA256 = "3b778ad99dcccb53133f8bb08afb8c9bd981c374ebb96d2497bb4e5935c60776"
RULES = ("1a", "1b", "2", "3", "4a", "4b", "4c", "5", "6")


def trace(source, classpath, frames, output, javac, java):
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError(
            "Sp2Bond.java must match Centres aaed608ee1d917fcd5f72964d9ca6227bd790804"
        )
    entry = "    Stats.INSTANCE.countRule(Math.max(priority1.getRuleIdx(), priority2.getRuleIdx()));"
    hook = """    System.err.println("stock-sp2\\t" + digraph.getMol().dumpDigraph(digraph)
        + "\\t" + priority1.getRuleIdx() + "\\t" + priority2.getRuleIdx());"""
    original = data.decode()
    assert original.count(entry) == 1

    def replay(cp):
        with frames.open() as stream:
            return subprocess.run(
                [java, "-Xmx512m", "-cp", cp, "MixedRingOrderOracle"],
                stdin=stream,
                text=True,
                capture_output=True,
                check=True,
            )

    original_run = replay(classpath)
    with tempfile.TemporaryDirectory() as work:
        patched = Path(work) / "Sp2Bond.java"
        patched.write_text(original.replace(entry, hook + "\n" + entry))
        subprocess.run(
            [javac, "--release", "17", "-cp", classpath, "-d", work, str(patched)],
            check=True,
        )
        diagnostic = replay(work + os.pathsep + classpath)
    assert diagnostic.stdout == original_run.stdout
    rules = {}
    for line in diagnostic.stderr.splitlines():
        prefix, name, a, b = line.split("\t")
        assert prefix == "stock-sp2" and name not in rules
        first, second = int(a), int(b)
        assert 0 <= first < len(RULES) and 0 <= second < len(RULES), line
        rules[name] = (RULES[first], RULES[second])
    with frames.open() as stream, output.open("w") as out:
        names = set()
        for line in stream:
            fields = line.rstrip("\n").split("\t")
            name = fields[0]
            assert name not in names and ":" in fields[5] and ";" not in fields[3]
            names.add(name)
            pair = rules.pop(name, None)
            assert (pair is None) == (fields[6] == "-"), (name, pair, fields[6])
            print(name, *(pair or ("-", "-")), fields[6], sep="\t", file=out)
        assert not rules
    print(original_run.stdout.strip())
    print(
        f"Identical stock focus results after instrumentation; {len(names)} indexed bond records."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sp2-source", type=Path, required=True)
    parser.add_argument("--classpath", required=True)
    parser.add_argument("--javac", default="javac")
    parser.add_argument("--java", default="java")
    parser.add_argument("frames", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    trace(
        args.sp2_source, args.classpath, args.frames, args.output, args.javac, args.java
    )
