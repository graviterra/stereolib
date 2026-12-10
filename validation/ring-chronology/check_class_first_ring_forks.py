"""Rule 4a class priority on entered nested-fork configurations."""

import argparse
from collections import Counter
from contextlib import nullcontext
from io import StringIO
from itertools import product
from pathlib import Path
from random import Random

from check_nested_twin_forks import label, labelled, molecule, term
from check_two_ring_alkene_hands import CCW, CW, ST, read, stock_row
from rdkit import Chem

LEFT = (((1, 0, 1), (1, 0, 0), 0), ((0, 1, 0), (1, 0, 0), 0), 0)
RIGHT = (((1, 1, 1), (0, 1, 1), 0), ((1, 0, 0), (0, 0, 0), 1), 0)


def random_term(rng, height):
    if not height:
        return rng.randrange(2)
    return random_term(rng, height - 1), random_term(rng, height - 1), rng.randrange(2)


def random_frames():
    rng = Random(3301)
    for i in range(140):
        height = rng.choice((2, 3))
        left = random_term(rng, height)
        right = random_term(rng, height)
        yield f"random-{i}", molecule(left, right)


def unit_class(letter):
    if letter is None:
        return 0
    return 1 if letter.islower() else 2


def inspect_case(name, frame, stream, class_census=None):
    mol, ends, sites = frame
    axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
    lab = labelled(mol)
    actual = label(lab.GetBondWithIdx(axis))
    outer = [label(lab.GetAtomWithIdx(sites[s])) for s in "LR"]
    kinds = tuple(map(unit_class, outer))
    answer = read(mol, bond_index=axis)
    end = answer.ends[1]
    if end.rule is not None:
        assert answer.descriptor == {"e": "seqTrans", "z": "seqCis"}.get(
            actual, actual
        ), (name, answer, actual)
    if class_census is not None:

        def signature(path):
            children = [signature(path + d) for d in "01" if path + d in sites]
            return unit_class(label(lab.GetAtomWithIdx(sites[path]))), tuple(
                sorted(children)
            )

        equal = signature("L") == signature("R")
        class_census[equal, end.rule, end.sphere] += 1
    if stream is not None:
        row = StringIO()
        stock_row(row, name, mol, ends, actual)
        additional = [
            f"{node}:{label(lab.GetAtomWithIdx(node)) or '-'}"
            for path, node in sites.items()
            if path + "0" in sites
            and mol.GetAtomWithIdx(node).GetChiralTag() in (CW, CCW)
        ]
        if additional:
            print(
                row.getvalue().rstrip("\n"), ",".join(additional), sep="\t", file=stream
            )
        else:
            stream.write(row.getvalue())
    return end.rule, end.sphere, answer.descriptor, actual, kinds


def check(stream, require, stock_trace=None):
    counts = Counter()
    classes = Counter()
    unresolved = []
    for name, frame in random_frames():
        rule, sphere, _, actual, kinds = inspect_case(name, frame, stream, classes)
        counts[rule] += 1
        if stock_trace is not None:
            ext, ring, letter = stock_trace[name]
            assert letter == (actual or "-") and ext == ("1a" if letter != "-" else "-")
            assert ring == ("-" if rule == "tie" else rule), (name, ring, rule)
        if rule is None:
            unresolved.append((name, actual, kinds))
        if require and kinds[0] != kinds[1]:
            assert (rule, sphere) == ("4a", 2), (name, kinds, rule, sphere)
    print("Random(3301)", counts, "unresolved", [(n, a) for n, a, _ in unresolved])
    print("Unordered class tree equality, public rule and sphere", dict(classes))
    if require:
        assert all(equal or rule == "4a" for equal, rule, _ in classes), classes
        assert all(not equal or rule != "4a" for equal, rule, _ in classes), classes
        assert counts == {"4a": 110, "4b": 23, "4c": 4, "tie": 3}, counts

    for swap, cis, mirror, exchange in product((False, True), repeat=4):
        mol, ends, sites = molecule(
            RIGHT if swap else LEFT, LEFT if swap else RIGHT, cis
        )
        axis = mol.GetBondBetweenAtoms(*ends)
        if exchange:
            axis.SetStereoAtoms(2, 4)
            axis.SetStereo(ST.STEREOTRANS if cis else ST.STEREOCIS)
        if mirror:
            for atom in mol.GetAtoms():
                if atom.GetChiralTag() in (CW, CCW):
                    atom.InvertChirality()
        name = f"witness-swap{int(swap)}-cis{int(cis)}-mirror{int(mirror)}-carrier{int(exchange)}"
        rule, sphere, _, actual, kinds = inspect_case(name, (mol, ends, sites), stream)
        assert kinds == ((2, 0) if swap else (0, 2)), (name, kinds)
        assert actual == ("Z" if swap == cis else "E"), (name, actual)
        if require:
            assert (rule, sphere) == ("4a", 2), (name, rule, sphere)
        elif name == "witness-swap0-cis1-mirror0-carrier0":
            print(name, rule, sphere, actual, kinds)


def deeper_and_missing(stream, require):
    left, right = LEFT, RIGHT
    for height in (4, 5):
        left, right = (left, left, 0), (left, right, 0)
        for swap in (False, True) if height == 4 else (False,):
            frame = molecule(right if swap else left, left if swap else right)
            name = f"deep-{height}-{int(swap)}"
            rule, sphere, _, actual, kinds = inspect_case(name, frame, stream)
            assert (actual, kinds) == (("Z", (2, 0)) if swap else ("E", (0, 2))), name
            if require:
                assert (rule, sphere) == ("4a", 2), name
    for site in ("L000", "R", "axis"):
        m, e, s = molecule(LEFT, RIGHT)
        if site == "axis":
            m.GetBondBetweenAtoms(*e).SetStereo(ST.STEREOANY)
        else:
            m.GetAtomWithIdx(s[site]).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
        rule, sphere, answer, actual, _ = inspect_case(
            "missing-" + site, (m, e, s), stream
        )
        assert answer is None
        if site == "axis":
            assert actual is None
            if require:
                assert (rule, sphere) == ("4a", 2)
        else:
            assert rule is None and actual == "Z"


def composed_counterexample(stream, require):
    # These lower twigs end a comparison at Rule 5 despite the second
    # physical word being different from the reverse-complement of the first.
    u = tuple(map(int, "00011000"))
    v = tuple(map(int, "00100100"))
    mirror = tuple(1 - bit for bit in reversed(u))
    a, b = u + v, u + mirror
    for name, left, right, expected in (
        ("ab", a, b, "E"),
        ("ba", b, a, "Z"),
        ("aa", a, a, None),
        ("bb", b, b, None),
    ):
        m, ends, sites = molecule(term(left), term(right))
        g = labelled(m)
        roots = tuple(label(g.GetAtomWithIdx(sites[k])) for k in "LR")
        actual = label(g.GetBondBetweenAtoms(*ends))
        assert (roots, actual) == (("r", "r"), expected), (name, roots, actual)
        if stream is not None:
            row = StringIO()
            stock_row(row, "composed-" + name, m, ends, actual)
            print(
                row.getvalue().rstrip("\n"),
                f"{sites['L']}:r,{sites['R']}:r",
                sep="\t",
                file=stream,
            )
        result = read(m, bond_index=m.GetBondBetweenAtoms(*ends).GetIdx())
        rule = result.ends[1].rule
        if require:
            if left == right:
                assert (result.descriptor, rule) == (None, "tie"), (name, result)
            else:
                assert (result.descriptor, rule, result.ends[1].sphere) == (
                    expected,
                    "4b",
                    4,
                ), (name, result)
        print(
            "composed",
            name,
            roots,
            actual,
            result.descriptor,
            rule,
            result.ends[1].sphere,
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    parser.add_argument("--measure", action="store_true")
    parser.add_argument(
        "--stock-trace",
        type=Path,
        help="Cross-check each random case against trace_stock_sp2_rules.py output.",
    )
    args = parser.parse_args()
    stock = None
    if args.stock_trace:
        rows = [line.split("\t") for line in args.stock_trace.read_text().splitlines()]
        stock = {name: fields for name, *fields in rows}
        assert len(stock) == len(rows)
    with (
        args.export_centres.open("w")
        if args.export_centres
        else nullcontext() as stream
    ):
        check(stream, not args.measure, stock)
        deeper_and_missing(stream, not args.measure)
        composed_counterexample(stream, not args.measure)
