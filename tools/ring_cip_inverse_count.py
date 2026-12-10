"""Enumerate the exact indexed descriptor fibre of a uniform CHCl ring.

A prefix is discarded only if a fully known interior comparison forces a
wrong descriptor. No bound on the deciding distance is assumed. The final
cyclic pass includes ties and all distances permitted by the forward rule.
A hyphen denotes an unassigned site. The prefix search can be exponential.
"""

import argparse
from collections import Counter
from hashlib import sha256

from chlorocycloalkane_recovery import _representative
from halocycloalkane_priority import assignments

W = "SSRRSSRRSSRRSSRRSRSSRSRR"
C = "SSRSRRSRSSRRSSRRSSRRSSRR"


def viable_extension(bits, target):
    last = len(bits) - 1
    # A comparison window first becomes available at its right endpoint.
    for radius in range(2, last // 2 + 1):
        i = last - radius
        for distance in range(2, radius + 1):
            forward = bits[i + distance] == bits[i + 1]
            backward = bits[i - distance] == bits[i - 1]
            if forward != backward:
                forced = "R" if (bits[i] == "1") != forward else "S"
                if forced != target[i]:
                    return False
                break
    return True


def inverse(target):
    if len(target) < 3 or set(target) - set("RSrs-"):
        raise ValueError("Expected at least three symbols from RSrs-")
    prefixes = [""]
    widths = []
    for _ in target:
        prefixes = [
            bits for prefix in prefixes for bit in "01"
            if viable_extension(bits := prefix + bit, target)
        ]
        widths.append(len(prefixes))
    # Exactly the forward CIP evaluator, including Rule 5 and unassigned sites.
    accepted = []
    for bits in prefixes:
        labels = assignments([17] * len(bits), [x == "1" for x in bits])
        if all((label.descriptor or "-") == wanted for label, wanted in zip(labels, target, strict=True)):
            accepted.append(bits)
    return accepted, widths


def molecular_classes(words):
    """Group numbered solutions by proper constitutional relabelling.

    Both canonical keys use unrestricted ring numbering. A mirror key may
    belong outside the supplied fibre (only uppercase letters flip in a mirror).
    The first returned hand word is an actual solution in the input numbering.
    """
    groups = {}
    for h in words:
        key = _representative(h)
        if key in groups:
            groups[key][1] += 1
        else:
            groups[key] = [h, 1]
    return [(key, groups[key][0], groups[key][1], _representative(key[::-1]))
            for key in sorted(groups)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", help="ordered labels from RSrs- (use -- before a leading hyphen)")
    parser.add_argument("--words", action="store_true", help="print every accepted indexed hand word")
    parser.add_argument("--classes", action="store_true",
                        help="group numbered solutions up to ring relabelling, including mirror information")
    options = parser.parse_args()
    target = options.target if options.target is not None else W + C
    words, widths = inverse(target)
    if options.words:
        for word in words:
            print(word)
    if options.classes:
        classes = molecular_classes(words)
        keys = {row[0] for row in classes}
        print("canonical_hand\tinput_numbered_witness\tembeddings\tmirror_key\tmirror_in_fibre")
        for key, witness, count, mirror in classes:
            print(key, witness, count, mirror, int(mirror in keys), sep="\t")
        print("Distinct molecular configurations:", len(classes))
        return
    if target != W + C:
        print("Indexed solutions:", len(words))
        return
    # A unique indexed presentation per configuration requires trivial
    # dihedral stabilizer of its descriptor word.
    n = len(target)
    if ((target * 2).find(target, 1) != n or target in target[::-1] * 2 or
            target != target[::-1].translate(str.maketrans("RS", "SR"))):
        raise RuntimeError("Target does not satisfy the symmetry hypotheses for this count")
    solutions = set(words)
    if any(w[::-1] not in solutions for w in words):
        raise RuntimeError("Solution set is not closed under the expected mirror action")
    total = Counter(word.count("1") for word in words)
    achiral = Counter(word.count("1") for word in words if word == word[::-1])
    print("Prefix counts:", *widths)
    print("Sorted solutions SHA-256 (ASCII words, each followed by LF):",
          sha256("".join(w + "\n" for w in sorted(words)).encode("ascii")).hexdigest())
    print("Chosen-face count | configurations | achiral | mirror pairs")
    for k in sorted(total):
        print(k, total[k], achiral[k], (total[k] - achiral[k]) // 2, sep=" | ")
    print("Total", len(words), sum(achiral.values()), (len(words) - sum(achiral.values())) // 2)


if __name__ == "__main__":
    main()
