"""Find shared mirror rotations on an oriented cycle with named feature tracks.

The input JSON contains "tracks" (a name-to-string mapping) and optionally
"mirror_pairs" (disjoint pairs of one-character labels, default [["D","L"]]).
Other symbols are mirror-fixed, including any explicit absence marker.
Position i on every track denotes the same anchor. Each track must have one
value per anchor. Shifts are in anchor positions along the donor direction.
All solutions are shift modulo period. The minimum_order_shift is one of
those solutions whose permutation has the minimum possible order.
"""
import argparse
import json
from math import lcm
from pathlib import Path


def mirror_registration(tracks, mirror_pairs=(("D", "L"),)):
    if not isinstance(tracks, dict) or not tracks:
        raise ValueError("Supply a nonempty mapping of named tracks")
    if not isinstance(mirror_pairs, (list, tuple)):
        raise ValueError("Supply a list of mirror pairs")
    mirror = {}
    for pair in mirror_pairs:
        if (not isinstance(pair, (list, tuple)) or len(pair) != 2
                or any(not isinstance(x, str) or len(x) != 1 for x in pair)):
            raise ValueError("A mirror pair contains two single-character labels")
        a, b = pair
        if a == b or a in mirror or b in mirror:
            raise ValueError("Mirror pairs must be disjoint pairs of distinct labels")
        mirror[a], mirror[b] = b, a

    if any(not isinstance(name, str) or not name or not isinstance(w, str) or not w
           for name, w in tracks.items()) or len({len(w) for w in tracks.values()}) != 1:
        raise ValueError("Supply named, nonempty strings of equal length")
    translation = str.maketrans(mirror)
    periods = {}
    moving = []
    fixed = []
    for name, word in tracks.items():
        period = (word + word).find(word, 1)
        periods[name] = period
        other = word.translate(translation)
        if other == word:
            fixed.append(name)
            continue
        half = period // 2
        if period % 2 or word[half:] + word[:half] != other:
            return {"conflict": [name]}
        moving.append(name)

    period = lcm(*periods.values())
    if moving:
        # Low bit gives the largest power of two dividing a positive period.
        ref = moving[0]
        two_part = periods[ref] & -periods[ref]
        for name in moving[1:]:
            if periods[name] & -periods[name] != two_part:
                return {"conflict": [ref, name]}
        for name in fixed:
            if periods[name] & -periods[name] >= two_part:
                return {"conflict": [ref, name]}
    repeats = len(next(iter(tracks.values()))) // period
    two_part = repeats & -repeats
    minimum_order = 2 * two_part if moving else 1
    return {"shift": period // 2 if moving else 0, "period": period,
            "minimum_rotation_order": minimum_order,
            "minimum_order_shift": period // 2 * (repeats // two_part) if moving else 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        spec = json.loads(args.input.read_text())
        if not isinstance(spec, dict) or "tracks" not in spec:
            raise ValueError("Expected an object containing tracks")
        result = mirror_registration(spec["tracks"], spec.get("mirror_pairs", [["D", "L"]]))
        print(json.dumps(result, indent=2))
    except (OSError, ValueError) as error:
        parser.exit(2, f"{error}\n")
