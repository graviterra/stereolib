"""Synthesize a ring with only the requested R/S, E/Z and M/P sites.

Input uses centres (methyl-bearing CH count), cores (lengths of double
bond runs) and words. Centres come first. A run of odd length reads Z/E,
even length M/P. Repeated words encode multiplicities. A projection
cannot distinguish a word from its mirror, so counts must match. For
pure E/Z, each listed copy requests a pair of mirror lifts. Otherwise
each copy requests one lift of the indicated word.

The result describes the traversal for the geometric constructor. It is
never supplied to the projection reader.
"""

import argparse
import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from exact_cover import read_json


def mirror(word):
    return word.translate(str.maketrans("RSMP", "SRPM"))


def alphabet(centres, cores):
    return ["RS"] * centres + ["ZE" if k % 2 else "MP" for k in cores]


def validate(data):
    if type(data) is not dict or set(data) != {"centres", "cores", "words"}:
        raise ValueError("expected centres, cores and words")
    h, cores, words = data["centres"], data["cores"], data["words"]
    if (
        type(h) is not int
        or h < 0
        or type(cores) is not list
        or any(type(k) is not int or k < 1 for k in cores)
        or not (h or cores)
        or type(words) is not list
    ):
        raise ValueError("expected at least one site and an array of words")
    if any(type(w) is not str or len(w) != h + len(cores) for w in words):
        raise ValueError("wrong length for a mixed word")
    letters = alphabet(h, cores) if words else []
    if any(
        any(x not in options for x, options in zip(w, letters, strict=True))
        for w in words
    ):
        raise ValueError("each word must give one valid letter for each site")
    if Counter(words) != Counter(map(mirror, words)):
        raise ValueError(
            "a projection requires equal counts under simultaneous R/S and M/P reversal"
        )
    return h, cores, words


@dataclass(frozen=True)
class Part:
    name: str
    order: int = 0

    @property
    def pitch(self):
        """Straight advance in units of 1.34 angstrom including exit bond."""
        return (
            self.order + 10
            if self.order
            else {"S": 6, "H": 6, "Q": 8, "T": 5}[self.name]
        )

    @property
    def arms(self):
        if self.order:
            return ("L", "R") if self.order % 2 else ("A", "B")
        return ("S" if self.name in ("H", "Q") else self.name,)


def layout(h, cores, capacity):
    # Q ends with the two sp carbons of a single triple bond.
    # Distances between successive branches alternate between 16 and 24.
    s, c = Part("S"), Part("C")
    upper = [Part("Q"), s]
    for j in range(h):
        upper.append(Part("H"))
        upper.extend([s] * (1 + j % 2))
    if h:
        # At least two spacers from the last branch to the first core.
        upper.append(s)
    for k in cores:
        upper.extend([Part("D", k), s])
    # The lower side has S at both ends and matches the upper side exactly.
    length = sum(cell.pitch for cell in upper)
    extra = (-length) % 6
    count = (length - 5 * extra) // 6
    while count < 2:
        upper.append(s)
        count += 1
    # Count available nonstereogenic signs, excluding the reference.
    available = upper.count(s) + count + extra + 6
    pad = max(0, (capacity - available + 1) // 2)
    upper.extend([s] * pad)
    count += pad
    lower = [s] + [Part("T")] * extra + [s] * (count - 1)
    assert sum(a.pitch for a in lower) == sum(a.pitch for a in upper)
    return upper + [c, s, c] + lower + [c, s, c]


def carbon_count(h, cores, capacity):
    """Count without expanding repeats or allocating coordinates."""
    upper = 1 + h + h // 2 + int(h > 0) + len(cores)
    pitch = 8 + 6 * (upper + h) + 10 * len(cores) + sum(cores)
    short = (-pitch) % 6
    lower = (pitch - 5 * short) // 6
    upper += max(0, 2 - lower)
    lower = max(2, lower)
    pad = max(0, (capacity - (upper + lower + short + 6) + 1) // 2)
    return (
        10
        + 9 * h
        + 8 * (upper + lower + 2 * pad + 2)
        + 4 * 9
        + 7 * short
        + 13 * len(cores)
        + sum(cores)
    )


def switch_weights(letters, first, reps, copies, outputs, neutral, size):
    """A single varying target for every multiplicity table up to copies.

    The memory has one ternary place per (word, binary digit). Only
    the target depends on the table. One active selector fixes the word
    and leaves exactly j free binary choices for digit j.
    """
    live = [i for i in range(len(letters)) if i != first]
    n, b = 1 << len(live), copies.bit_length()
    length = n * b
    d, jbase = 3**length, 4 ** (b - 1)
    high = d * jbase * (n + 1) * (length + 2)
    weights = [2 * high] * size
    for k, site in enumerate(live):
        weights[outputs[site][0]] = d * jbase * (1 << k)
    memory = 0
    place = 1
    counts = Counter(reps)
    for address in range(n):
        word = [p[0] for p in letters]
        for k, site in enumerate(live):
            word[site] = letters[site][(address >> k) & 1]
        count = counts["".join(word)]
        if count > copies:
            raise ValueError("multiplicity exceeds --switch bound")
        for j in range(b):
            slot = b * address + j
            if (count >> j) & 1:
                memory += place
            suffix = (jbase - 4**j) // 3
            weights[neutral[2 * slot]] = (
                high + place + d * (suffix + jbase * (n - 1 - address))
            )
            weights[neutral[2 * slot + 1]] = place
            place *= 3
    for r in range(b - 1):
        for k in (0, 1):
            weights[neutral[2 * (length + r) + k]] = d * 4**r
    target = high + memory + d * ((jbase - 1) // 3 + jbase * (n - 1))
    return weights, target


def design(data, capacity=0, *, switch=None, max_carbons=None):
    h, cores, words = validate(data)
    if type(capacity) is not int or capacity < 0:
        raise ValueError("nonnegative selector capacity expected")
    if switch is not None and (type(switch) is not int or switch < 1):
        raise ValueError("positive integer --switch bound expected")
    chiral = bool(h or any(k % 2 == 0 for k in cores))
    count = len(words) // (1 + chiral)
    if max_carbons is not None and carbon_count(h, cores, capacity) > max_carbons:
        raise ValueError("layout exceeds the requested carbon budget")
    if switch is not None:
        b = switch.bit_length()
        count = 2 * ((b << (h + len(cores) - chiral)) + b - 1)
    capacity = max(count, capacity)
    if max_carbons is not None and carbon_count(h, cores, capacity) > max_carbons:
        raise ValueError(
            "layout exceeds the requested carbon budget, raise --max-carbons if appropriate"
        )
    letters = alphabet(h, cores)
    first = next((i for i, p in enumerate(letters) if p != "ZE"), None)
    reps = sorted(w for w in words if first is None or w[first] == letters[first][0])
    parts = layout(h, cores, capacity)
    # Each output bit is the relative sign of one arm, corrected for
    # which ring neighbour has priority. An odd core fixes its right arm.
    neutral = []
    outputs = []
    index = 0
    centre = 0
    for part in parts:
        if part.name == "H":
            previous = centre == 0 or centre == h - 1 or centre % 2 == 1
            outputs.append((index, 1 if previous else -1))
            centre += 1
        elif part.order:
            outputs.append((index if part.order % 2 else index + 1, 1))
        elif index:
            neutral.append(index)
        index += len(part.arms)
    if len(neutral) < capacity:
        raise ArithmeticError("layout lacks neutral arms")
    if switch is not None:
        weights, target = switch_weights(
            letters, first, reps, switch, outputs, neutral, index
        )
    else:
        # A positive sign relative to g encodes zero. The target 2B-1
        # permits just one row bit, whose value determines all output bits.
        B = 1 << len(letters)
        target = 2 * B - 1
        weights = [2 * B] * index
        for i, (arm, _) in enumerate(outputs):
            weights[arm] = 1 << i
        for arm, w in zip(neutral[: len(reps)], reps, strict=True):
            value = sum(
                (x == p[1]) << i
                for i, (x, p) in enumerate(zip(w, letters, strict=True))
            )
            weights[arm] = target - value
    weights[0] = 2 * target - sum(weights[1:])
    for arm, sign in outputs:
        weights[arm] *= sign
    return parts, weights


def arguments(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("input", type=Path)
    parser.add_argument(
        "--switch",
        type=int,
        metavar="K",
        help="keep all but three projected carbons fixed across tables of multiplicity at most K",
    )
    parser.add_argument(
        "--capacity",
        type=int,
        default=0,
        help="reserve at least this many row positions",
    )
    parser.add_argument(
        "--max-carbons",
        type=int,
        default=50000,
        help="limit expansion of compact CLI problems (default 50000)",
    )
    args = parser.parse_args()
    return design(
        read_json(args.input),
        args.capacity,
        switch=args.switch,
        max_carbons=args.max_carbons,
    )


if __name__ == "__main__":
    parts, weights = arguments(__doc__)
    print(
        json.dumps(
            {"parts": [p.order or p.name for p in parts], "weights": weights}, indent=2
        )
    )
