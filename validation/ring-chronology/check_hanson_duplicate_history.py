"""Replay historical Rule 2 on Figure 7 (VS007) and four-arm isotope controls.

The release jar supplies the whole CDK labeller. The June column substitutes
only the 2017-06-07 Rule2.java; the zero column changes only the release's
duplicate comparison. Neither overlay substitutes the rest of the June engine
or the paper's separately proposed Rule 1b. Atom numbers in output are one-based.

Inputs:
  https://github.com/SiMolecule/centres/releases/download/1.0/centres.jar
  https://github.com/SiMolecule/centres (the two source revisions below)
  https://github.com/CIPValidationSuite/ValidationSuite/tree/6b9f9db46dadc6749da8234b05164e1e0fb413b9
  https://chemapps.stolaf.edu/jmol/cip/oldDocs/cip_testSuites_2017-06-25.zip

With RDKit 2025.09.6 and JDK 17+, set CENTRES_JAR and point --suite-dir at
the pinned ValidationSuite files listed above. Use
--centres-repo for offline source, --suite-dir for both SDF encodings, and
--archive-2017 for the optional June 2017 ZIP. Standard output is TSV.
"""

import argparse
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from zipfile import ZipFile

from check_isotope_serializations import JAR_SHA256, rows, series


RULE_PATH = "core/src/main/java/com/simolecule/centres/rules/Rule2.java"
JUNE = "29371daf33a7d31884b3a8d00a5504dd7022fe59"
RELEASE = "aaed608ee1d917fcd5f72964d9ca6227bd790804"
SOURCE_HASH = {
    JUNE: "4ebfe2272fd003d54de03cf576107f93163842f2eba91c14fcb5abfe744cc46e",
    RELEASE: "4a2a1a0158ff32bf460df96bdd34d400d7c239073bb659b7d16048ffbabcd644",
}
SUITE_HASH = {
    "compounds.smi": "df178635c00b6c41fad820d2609fc4ff18403c63dec4e5c3e1756a6db5858059",
    "compounds_2d.sdf": "60c0fb2d2e6f8fb19bb83b8bd976231c440ad09cab173e4934b549176ce174b8",
    "compounds_3d.sdf": "28a000b36506dabe5a45f6d7672451c61c6e34f3e0f027f2599000d850273325",
}
ZIP_HASH = "7915efecad2eb72717d2b528494525927f3ffb206a4337a4f02c074cb83b26f4"
NORMALIZED_HASH = "48d04766eebfad5b288f05f0534f59f60fa0a650ce951f7365fb0a4e0486d6b4"


def check(actual, expected):
    if actual != expected:
        raise ValueError(f"Expected {expected!r}, observed {actual!r}")


def java(*args):
    env = {k: v for k, v in os.environ.items()
           if k not in {"CLASSPATH", "JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"}}
    result = subprocess.run(["java", "-Xmx256m", *map(str, args)], capture_output=True,
                            text=True, timeout=90, env=env)
    if result.returncode:
        raise RuntimeError(result.stderr or result.stdout)
    return result.stdout


def overlay(work, jar, revision, repo):
    if repo:
        raw = subprocess.check_output(["git", "-C", repo, "show", f"{revision}:{RULE_PATH}"])
    else:
        url = f"https://raw.githubusercontent.com/SiMolecule/centres/{revision}/{RULE_PATH}"
        with urlopen(url, timeout=30) as response:
            raw = response.read()
    check(sha256(raw).hexdigest(), SOURCE_HASH[revision])
    source = raw.decode()
    if revision == RELEASE:
        # All physical atoms in the test have positive weight. With a scalar
        # mass of zero two copies tie, and any real atom outranks a copy.
        marker = "    int aMassNum ="
        check(source.count(marker), 1)
        source = source.replace(marker, """    if (a.getEnd().isDuplicate() || b.getEnd().isDuplicate())
      return Boolean.compare(b.getEnd().isDuplicate(), a.getEnd().isDuplicate());
""" + marker)
    path = work / revision
    path.mkdir()
    file = path / "Rule2.java"
    file.write_text(source)
    java("-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp", jar, "-d", path, file)
    return os.pathsep.join(map(str, (path, jar)))


def read_labels(classpath, path, count):
    result = {}
    for line in java("-cp", classpath, "com.simolecule.centres.LabelCip", path).splitlines():
        label, title, *_ = line.split("\t")
        if title in result:
            raise ValueError(f"Duplicate record {title!r}")
        result[title] = label
    check(len(result), count)
    return result


def history_archive(source, work):
    check(sha256(source.read_bytes()).hexdigest(), ZIP_HASH)
    records = []
    with ZipFile(source) as archive:
        for name in sorted(archive.namelist()):
            if not name.endswith(".sdf") or name.endswith("stereo_test_cases.sdf"):
                continue
            content = archive.read(name).decode("latin-1").replace("\r\n", "\n")
            _, body = content.split("\n", 1)
            records.append(Path(name).stem + "\n" + body.replace("> <JMOL_CIP>", "> <CIP_LABELS>"))
    check(len(records), 429)
    data = "".join(records).encode()
    check(sha256(data).hexdigest(), NORMALIZED_HASH)
    path = work / "archive429.sdf"
    path.write_bytes(data)
    return path


def check_corpus(classes, path):
    historical = path.name == "archive429.sdf"
    count = 429 if historical else 300
    june, stock, zero = (read_labels(cp, path, count) for cp in classes)
    check(list(june), list(stock))
    check(zero, stock)
    changed = {key for key in stock if june[key] != stock[key]}
    check(changed, {"AY236_020"} if historical else {"VS007", "VS176", "VS179", "VS185"})
    print("differences_from_stock", path.name, count, len(changed), 0, 0, sep="\t")
    if not historical:
        site = {"compounds.smi": 2, "compounds_2d.sdf": 13, "compounds_3d.sdf": 8}[path.name]
        check((june["VS007"], stock["VS007"]), (f"{site}R", ""))
    for key in sorted(changed):
        print("record", f"{path.name}/{key}", 1, june[key] or "-", stock[key] or "-",
              zero[key] or "-", sep="\t")


def check_orders(classes, work):
    path = work / "orders.smi"
    lines = []
    expected = {}
    for label, names, arms, fourth, spectator, _, r_count in series():
        if len(arms) == 4:
            expected[label] = r_count
            for _, order, smiles, _, _ in rows(label, names, arms, fourth, spectator):
                lines.append(f"{smiles}\t{label}/{order}\n")
    path.write_text("".join(lines))
    observations = [read_labels(cp, path, len(lines)) for cp in classes]
    for label, r_count in expected.items():
        counts = [Counter(hand for title, hand in labels.items() if title.startswith(label + "/"))
                  for labels in observations]
        check(counts, [Counter({"1S": 24}), Counter({"1S": 24 - r_count, "1R": r_count}),
                       Counter({"1S": 24})])
        print("four_arm_R_S", label, 24, *(f"{c['1R']}/{c['1S']}" for c in counts), sep="\t")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--centres-jar", type=Path, default=os.environ.get("CENTRES_JAR"))
    parser.add_argument("--centres-repo", type=Path)
    parser.add_argument("--suite-dir", type=Path, help="Directory containing the pinned compounds.smi, compounds_2d.sdf and compounds_3d.sdf")
    parser.add_argument("--archive-2017", type=Path)
    args = parser.parse_args()
    if not args.centres_jar:
        parser.error("Supply --centres-jar or CENTRES_JAR")
    if args.suite_dir is None and not (Path(__file__).resolve().parents[1] / "compounds.smi").is_file():
        parser.error("Supply --suite-dir with the pinned ValidationSuite files listed in --help")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        jar = args.centres_jar.resolve()
        check(sha256(jar.read_bytes()).hexdigest(), JAR_SHA256)
        classes = (overlay(work, jar, JUNE, args.centres_repo), jar,
                   overlay(work, jar, RELEASE, args.centres_repo))
        paths = ([args.suite_dir / name for name in SUITE_HASH] if args.suite_dir else
                 [Path(__file__).resolve().parents[1] / "compounds.smi"])
        print("type\tinput\trecords\tJune_Rule2\tCentres_1.0\tzero_duplicates")
        for path in paths:
            check(sha256(path.read_bytes()).hexdigest(), SUITE_HASH[path.name])
            check_corpus(classes, path)
        if args.archive_2017:
            check_corpus(classes, history_archive(args.archive_2017, work))
        check_orders(classes, work)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled for the molecular permutation controls")
    main()
