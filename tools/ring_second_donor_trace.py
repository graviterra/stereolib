"""A single CIP comparison flag per active site, on a ring where each is axial.

Use A>=5, cyclically ordered active sites and constitutional-key-ordered pendant
pairs for the hand convention. The input trace records 1 exactly for sites whose
first Rule 4b decision is at the second active donor on either arm. This is
additional information from a CIP calculation on a specified structure.
"""

from itertools import product


def _bits(word):
    if not isinstance(word, str) or len(word) < 5 or set(word) - {"0", "1"}:
        raise ValueError("Expected at least five cyclic binary entries")
    return [int(c) for c in word]


def encode(hands):
    """Calculate the second-donor flags for the theorem's all-axial domain."""
    h = _bits(hands)
    n = len(h)
    return "".join(
        str(h[i - 2] ^ h[i - 1] ^ h[(i + 1) % n] ^ h[(i + 2) % n]) for i in range(n)
    )


def seed_length(n):
    """Minimum number of binary hand observations needed given just an attainable trace."""
    if type(n) is not int or n < 5:
        raise ValueError("Expected an active-site count of at least five")
    return 1 + int(n % 2 == 0) + 2 * int(n % 3 == 0)


def decode(trace, *, prefix=""):
    """Return all indexed hand words consistent with the trace and supplied prefix.

    No compatible hand word is represented by an empty tuple. Any consecutive
    seed_length(n) hands suffice when indexed starting at the first seed site.
    """
    t = _bits(trace)
    n = len(t)
    if not isinstance(prefix, str) or len(prefix) > n or set(prefix) - {"0", "1"}:
        raise ValueError("Expected a binary hand prefix no longer than the trace")
    words = []
    for first in product((0, 1), repeat=4):
        h = list(first)
        for i in range(2, n - 2):
            h.append(t[i] ^ h[i - 2] ^ h[i - 1] ^ h[i + 1])
        if not all(
            t[i] == h[i - 2] ^ h[i - 1] ^ h[(i + 1) % n] ^ h[(i + 2) % n]
            for i in (0, 1, n - 2, n - 1)
        ):
            continue
        word = "".join(map(str, h))
        if word.startswith(prefix):
            words.append(word)
    return tuple(words)


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    choices = cli.add_mutually_exclusive_group(required=True)
    choices.add_argument("--encode", metavar="HANDS")
    choices.add_argument("--decode", metavar="TRACE")
    cli.add_argument("--prefix", default="")
    args = cli.parse_args()
    if args.encode is not None:
        if args.prefix:
            cli.error("--prefix applies only to --decode")
        print(encode(args.encode))
    else:
        for h in decode(args.decode, prefix=args.prefix):
            print(h)
