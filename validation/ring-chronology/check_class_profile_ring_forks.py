"""Replay all height-two arm pairs or every height-three class-profile collision."""

import argparse
from collections import Counter
from contextlib import ExitStack
from functools import cache
from itertools import product
from pathlib import Path

from check_class_first_ring_forks import inspect_case
from check_nested_twin_forks import fork_kind, molecule, term
from check_two_ring_alkene_hands import read


@cache
def profile(word):
    if len(word) == 1:
        return (2, ())
    mid = len(word) // 2
    return fork_kind(word), tuple(sorted((profile(word[:mid]), profile(word[mid:]))))


def check(stream, stock_trace, height=2, shard=None, log=None, replay_trace=False):
    words = tuple(product((0, 1), repeat=2**height))
    count = Counter()
    stock_count = Counter()
    expected_rows = 0
    withheld = []
    for a, b in product(words, repeat=2):
        related = profile(a) == profile(b)
        if height == 3 and not related:
            continue
        expected_rows += 1
        if shard is not None and (expected_rows - 1) % 2 != shard:
            continue
        name = f"w{''.join(map(str, a))}-w{''.join(map(str, b))}"
        frame = molecule(term(a), term(b))
        if replay_trace:
            mol, ends, _ = frame
            result = read(mol, bond_index=mol.GetBondBetweenAtoms(*ends).GetIdx())
            end = result.ends[1]
            rule, sphere, answer = end.rule, end.sphere, result.descriptor
            letter = stock_trace[name][2]
            actual = None if letter == "-" else letter
            if rule is not None:
                assert answer == {"z": "seqCis", "e": "seqTrans"}.get(actual, actual), (
                    name,
                    result,
                    letter,
                )
        else:
            rule, sphere, answer, actual, _ = inspect_case(name, frame, stream)
        assert related == (rule != "4a"), (name, rule, sphere)
        count[related, rule] += 1
        if log:
            print(
                name,
                rule or "unresolved",
                sphere,
                answer or "-",
                actual or "-",
                sep="\t",
                file=log,
                flush=True,
            )
        if rule is None:
            withheld.append(name)
            if len(withheld) <= 3:
                print("Withheld", name, actual, flush=True)
        if stock_trace is not None:
            ext, ring, letter = stock_trace.pop(name)
            assert letter == (actual or "-")
            assert ext == ("1a" if actual is not None else "-")
            assert related == (ring != "4a"), (name, ring)
            if rule is not None:
                assert ring == ("-" if rule == "tie" else rule), (name, ring, rule)
            stock_count[related, ring] += 1
    # The published finite panels have no unresolved case. Retain the
    # full list until the end so a regression still reports its extent.
    assert not withheld, (len(withheld), withheld[:12])
    assert expected_rows == (256 if height == 2 else 6944)
    if height == 2 and shard is None:
        assert sum(n for (related, _), n in count.items() if related) == 80, count
    assert sum(count.values()) == expected_rows // (2 if shard is not None else 1)
    print(
        f"{sum(count.values())} physical height-{height} comparisons, public counts",
        dict(count),
    )
    if stock_trace is not None:
        # A shard may consume its own trace or one half of the combined trace.
        assert not stock_trace or (
            shard is not None and len(stock_trace) == expected_rows // 2
        )
        print("Stock endpoint counts", dict(stock_count))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--height",
        type=int,
        choices=(2, 3),
        default=2,
        help="At height three replay all profile collisions.",
    )
    parser.add_argument(
        "--shard",
        type=int,
        choices=(0, 1),
        help="Replay the indicated half of this panel.",
    )
    parser.add_argument(
        "--readings",
        type=Path,
        help="Write case, public rule/sphere/descriptor, and RDKit descriptor.",
    )
    parser.add_argument("--export-centres", type=Path)
    parser.add_argument("--stock-trace", type=Path)
    parser.add_argument(
        "--replay-trace",
        action="store_true",
        help="Recheck the public reader directly against frozen stock labels and rule indices.",
    )

    args = parser.parse_args()
    if args.replay_trace and (not args.stock_trace or args.export_centres):
        parser.error(
            "--replay-trace requires --stock-trace and excludes --export-centres"
        )
    stock = None
    if args.stock_trace:
        rows = [line.split("\t") for line in args.stock_trace.read_text().splitlines()]
        stock = {name: fields for name, *fields in rows}
        assert len(stock) == len(rows)
    with ExitStack() as files:
        stream = (
            files.enter_context(args.export_centres.open("w"))
            if args.export_centres
            else None
        )
        log = files.enter_context(args.readings.open("w")) if args.readings else None
        check(stream, stock, args.height, args.shard, log, args.replay_trace)
