"""Compare the period criterion with direct rotations and D/L orbit enumeration."""
from itertools import combinations_with_replacement, product
from collections import Counter
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from cyclic_mirror_registration import mirror_registration


def shifts(word):
    other = word.translate(str.maketrans("DL", "LD"))
    return frozenset(i for i in range(len(word)) if word[i:] + word[:i] == other)


def check_tracks():
    singles = panels = 0
    for n in range(1, 9):
        representatives = {}
        for alphabet in ("DL.", "46"):
            for letters in product(alphabet, repeat=n):
                word = "".join(letters)
                expected = shifts(word)
                verify({"site": word}, {"site": expected}, n)
                representatives.setdefault(expected, word)
                singles += 1
        for sets in combinations_with_replacement(representatives, 3):
            expected = dict(zip(("a", "b", "c"), sets, strict=True))
            tracks = {key: representatives[s] for key, s in expected.items()}
            verify(tracks, expected, n)
            panels += 1
    return singles, panels


def verify(tracks, expected, n):
    result = mirror_registration(tracks)
    allowed = frozenset.intersection(*expected.values())
    if "conflict" in result:
        conflict = [expected[key] for key in result["conflict"]]
        assert not allowed and 1 <= len(conflict) <= 2
        assert not frozenset.intersection(*conflict)
        assert len(conflict) == 1 or all(conflict)
    else:
        assert frozenset(range(result["shift"], n, result["period"])) == allowed
        assert result["minimum_rotation_order"] == min(n // gcd(n, s) for s in allowed)
        witness = result["minimum_order_shift"]
        assert witness in allowed and n // gcd(n, witness) == result["minimum_rotation_order"]


def check_counts():
    cases = 0
    for n in range(1, 13):
        for m in range(1, n + 1):
            if n % m:
                continue
            step = n // m
            def canonical(word):
                return min(word[i:] + word[:i] for i in range(0, n, step))
            words = {canonical("".join(w)) for w in product("DL", repeat=n)}
            self_mirror = sum(canonical(w.translate(str.maketrans("DL", "LD"))) == w
                              for w in words)
            orders = [m // gcd(m, k) for k in range(m)]
            assert m * self_mirror == sum(2 ** (n // d) for d in orders if d % 2 == 0)
            if (n, m) == (8, 4):
                assert (len(words), self_mirror) == (70, 6)
            cases += 1
    return cases


def check_reversal():
    balanced = [w for w in product("DL", repeat=4) if w.count("D") == 2]
    counts = Counter()
    for anchors, branches in product(balanced, repeat=2):
        def matches(sign):
            return any(all(w[(sign * i + k) % 4] != w[i]
                           for w in (anchors, branches) for i in range(4))
                       for k in range(4))
        counts[matches(1), matches(-1)] += 1
    assert counts == {(True, True): 12, (True, False): 8, (False, True): 16}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    singles, panels = check_tracks()
    print(f"Checked {singles} single tracks against all rotations and {panels} "
          "three-track panels spanning all observed combinations of rotation sets.")
    print(f"Verified {check_counts()} free cyclic actions through 12 residues. "
          "Four anchors with a branch apiece give 70 configurations, six self-mirror.")
    check_reversal()
    print("Allowing donor-order reversal misclassifies all 16 chiral cases "
          "among the 36 separately balanced ring and branch assignments.")
