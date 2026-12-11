"""Compare stock Centres 1.0 with the candidate Rule 4a child-order intervention.

Both readers use the same input and pinned release jar. When the active sorter
ends at Rule 4a, the candidate compares its earlier rules deeply before 4a.
"""

import argparse
import csv
import hashlib
import os
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

JAR_SHA256 = "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd"
SORT_SHA256 = "b45257bb4fe69ef4dff9bab396e52728acd6e94ed37e7956898bcef35cb5eac3"
INHERITED_SHA256 = "4891908213f816d4cf3f25568b2fa1ec726868709b2ba239774d5d3bc0c37540"
ORIGINAL = b"rule.getComparision(a, b, deep)"
INHERITED = (
    b"rule.getComparision(a, b, deep || (i + 1 < rules.size() && "
    b"rules.get(rules.size() - 1) instanceof Rule4a))"
)
SD_SUFFIXES = {".sdf", ".sd", ".mol", ".mdl"}
SMILES_SUFFIXES = {".smi", ".smiles", ".csmi", ".cxsmi", ".can", ".ism"}


def checked_bytes(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {path}. Expected {digest}.")
    return data


def run_java(work, *args):
    # Use the host Java without user agents, classpath, options or annotation processors.
    java = shutil.which("java")
    if java is None:
        raise ValueError("A JDK with java on PATH is required")
    command = [
        str(Path(java).resolve()),
        "-Xmx256m",
        "-Dfile.encoding=UTF-8",
        *map(str, args),
    ]
    run = subprocess.run(
        command,
        check=False,
        cwd=work,
        env={"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8"},
        text=True,
        encoding="utf-8",
        capture_output=True,
    )
    errors = [
        line
        for line in run.stderr.splitlines()
        if line.startswith(
            ("ERROR", "Exception", "Could not open", "Usage:", "[ERROR]")
        )
    ]
    if run.returncode or errors:
        raise ValueError(
            (run.stderr or run.stdout).strip()
            or f"Java exited with status {run.returncode}"
        )
    return run.stdout


def classpaths(work, jar_path, sort_path):
    jar = work / "centres.jar"
    jar.write_bytes(checked_bytes(jar_path, JAR_SHA256))
    original = checked_bytes(sort_path, SORT_SHA256)
    if original.count(ORIGINAL) != 1:
        raise ValueError("Expected one stock Sort comparison")
    candidate = original.replace(ORIGINAL, INHERITED)
    if hashlib.sha256(candidate).hexdigest() != INHERITED_SHA256:
        raise ValueError("Candidate Sort source digest mismatch")
    source = work / "Sort.java"
    source.write_bytes(candidate)
    classes = work / "classes"
    classes.mkdir()
    run_java(
        work,
        "-m",
        "jdk.compiler/com.sun.tools.javac.Main",
        "-proc:none",
        "-cp",
        jar,
        "-d",
        classes,
        source,
    )
    return str(jar), os.pathsep.join((str(classes), str(jar)))


def marker(index):
    return f"CentresRule4aRecord{index}"


def structure_input(path, work):
    suffix = path.suffix.lower()
    if suffix not in SD_SUFFIXES | SMILES_SUFFIXES:
        raise ValueError(f"Unsupported structure file extension {path.suffix!r}")
    sdf = suffix in SD_SUFFIXES
    dest = work / ("records.sdf" if sdf else "records.smi")
    titles = []
    with path.open(encoding="utf-8") as src, dest.open("w", encoding="utf-8") as out:
        if sdf:
            record = []
            for line in src:
                if line.rstrip("\n") == "$$$$":
                    write_sd_record(record, titles, out)
                    record.clear()
                else:
                    record.append(line)
            if any(line.strip() for line in record):
                write_sd_record(record, titles, out)
        else:
            for line in src:
                if line.strip():
                    # Append after any CXSMILES fields. CDK parses these before the title.
                    out.write(line.rstrip("\n") + "\t" + marker(len(titles)) + "\n")
                    titles.append(None)
    if not titles:
        raise ValueError("No structure records")
    return dest, titles


def write_sd_record(lines, titles, out):
    if len(lines) < 5 or not any(line.rstrip() == "M  END" for line in lines[4:]):
        raise ValueError(f"Missing molfile header or M  END at record {len(titles)}")
    # Preserve atom order and all structural fields. CDK may trim an input title.
    out.write(marker(len(titles)) + "\n")
    out.writelines(lines[1:])
    if not lines[-1].endswith("\n"):
        out.write("\n")
    out.write("$$$$\n")
    titles.append(lines[0].rstrip("\n"))


def labels(work, classpath, records, titles):
    text = run_java(work, "-cp", classpath, "com.simolecule.centres.LabelCip", records)
    lines = text.split("\n")
    if lines.pop() != "" or len(lines) != len(titles):
        raise ValueError(f"Expected {len(titles)} assignments, received {len(lines)}")
    result = []
    for i, (line, title) in enumerate(zip(lines, titles)):
        label, separator, tagged = line.partition("\t")
        token = marker(i)
        if not separator or not (tagged == token or tagged.endswith("\t" + token)):
            raise ValueError(f"Missing or misordered assignment at record {i}")
        if title is None:
            title = "" if tagged == token else tagged[: -(len(token) + 1)]
        result.append((title, label))
    return result


def compare(args):
    with TemporaryDirectory(prefix="centres-rule4a-") as directory:
        work = Path(directory)
        stock, inherited = classpaths(work, args.centres, args.sort_source)
        # Publish rows only after every input file has been read successfully.
        with (work / "report.tsv").open("w+", encoding="utf-8", newline="") as report:
            writer = csv.writer(report, delimiter="\t", lineterminator="\n")
            writer.writerow(
                ("structure", "record_index", "title", "stock", "inherited")
            )
            basenames = Counter(path.name for path in args.structures)
            for file_index, path in enumerate(args.structures):
                identity = (
                    path.name
                    if basenames[path.name] == 1
                    else f"{file_index + 1}:{path.resolve()}"
                )
                try:
                    records, titles = structure_input(path, work)
                    baseline = labels(work, stock, records, titles)
                    candidate = labels(work, inherited, records, titles)
                    for i, ((title, before), (other_title, after)) in enumerate(
                        zip(baseline, candidate)
                    ):
                        if title != other_title:
                            raise ValueError(f"Title mismatch at record {i}")
                        writer.writerow((identity, i, title, before, after))
                except (OSError, ValueError) as exc:
                    raise ValueError(f"{path}: {exc}") from exc
            report.seek(0)
            shutil.copyfileobj(report, sys.stdout)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--centres", required=True, type=Path, help="Centres 1.0 release jar"
    )
    cli.add_argument(
        "--sort-source", required=True, type=Path, help="unmodified release Sort.java"
    )
    cli.add_argument(
        "structures", nargs="+", type=Path, help="UTF-8 SDF, molfile or SMILES input"
    )
    try:
        compare(cli.parse_args())
    except (OSError, ValueError) as exc:
        cli.exit(1, f"{cli.prog}: {exc}\n")
