"""Assign the alkene descriptor for the four three-child hydrocarbon templates.

Each arm has three children, in decreasing constitutional priority, with the
donor frames defined in the tied-child research note. The reference drawing
has K cis to the left carrier. Hand 0 denotes the written @ at the fork in
that drawing, where the children are written in reverse constitutional order.
"""

import argparse
from dataclasses import dataclass
from itertools import combinations

WIDTHS = {"strict": (1, 1, 1), "top": (2, 1), "bottom": (1, 2), "all": (3,)}


@dataclass(frozen=True)
class Arm:
    classes: tuple[int, ...]
    fork: str  # Auxiliary on the alkene-rooted occurrence.

    def key(self, policy):
        if policy == "inherited":
            return self.fork != "-", self.classes
        if policy == "stock":
            return self.fork != "-", tuple(sorted(self.classes, reverse=True)), self.classes
        raise ValueError(f"Unknown policy {policy!r}")


def arm(shape, classes, hand):
    if shape not in WIDTHS or len(classes) != 3 or any(x not in (0, 1, 2) for x in classes):
        raise ValueError("Expected a known shape and three class ranks from 0, 1 and 2")
    if hand not in (0, 1):
        raise ValueError("The fork hand must be 0 or 1")
    start = 0
    normalized = []
    repeated = False
    for width in WIDTHS[shape]:
        block = classes[start:start + width]
        start += width
        repeated |= len(set(block)) < width
        hand ^= sum(first < second for first, second in combinations(block, 2)) % 2
        normalized.extend(sorted(block, reverse=True))
    return Arm(tuple(normalized), "-" if repeated else ("S", "R")[hand])


def descriptor(left, right, policy):
    """Return the reference-face descriptor and the deciding rule at the branched end."""
    left_key, right_key = left.key(policy), right.key(policy)
    if left_key != right_key:
        return ("Z" if left_key > right_key else "E"), "4a"

    # The fixed carriers carry R on the left and S on the right. A like
    # carrier/fork pair precedes an unlike one. An absent fork ties here.
    left_like, right_like = left.fork == "R", right.fork == "S"
    if left_like != right_like:
        return ("Z" if left_like else "E"), "4b"
    if 2 in left.classes:
        return "E", "4b"
    if 0 in left.classes:
        return "Z", "4b"
    return "seqCis", "5"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape", choices=WIDTHS)
    parser.add_argument("left", help="Three donor classes, e.g. 022")
    parser.add_argument("right", help="Three donor classes, e.g. 200")
    parser.add_argument("--hands", choices=["00", "01", "10", "11"], default="00",
                        help="Left and right fork hands (0 = @, 1 = @@)")
    args = parser.parse_args()
    try:
        left, right = [arm(args.shape, tuple(map(int, word)), int(hand))
                       for word, hand in zip((args.left, args.right), args.hands)]
    except ValueError as e:
        parser.error(str(e))
    for policy in ("stock", "inherited"):
        letter, rule = descriptor(left, right, policy)
        print(f"{policy}\t{letter}\t{rule}")
