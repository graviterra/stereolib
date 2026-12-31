"""Measure a ring readback channel and invert its unlabelled reports.

An empirical diagnostic for the exact generator, versions and settings reported.
Run in a fresh process. Carbon-only indexed rings use the legacy stereo reader.
The reconstruction step sees only the unordered multiset of bracelets.
"""

import sys
from collections import Counter
from collections.abc import Sequence
from functools import lru_cache
from itertools import product
from pathlib import Path

import rdkit
from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from cyclic_polyene_smiles import encode


def require(ok: bool, details: object) -> None:
    if not ok:
        raise ValueError(details)


def rotate(word: str, i: int) -> str:
    return word[i:] + word[:i]


@lru_cache(maxsize=32768)
def bracelet(word: str) -> str:
    return min(rotate(w, i) for w in (word, word[::-1]) for i in range(len(w)))


def flip(word: str, i: int) -> str:
    return word[:i] + ("t" if word[i] == "c" else "c") + word[i + 1 :]


def predicted(word: str) -> tuple[str, ...]:
    if word.count("c") % 2:
        return tuple(sorted(bracelet(flip(word, i)) for i in range(len(word))))
    return (bracelet(word),) * len(word)


def recover(cards: Sequence[str]) -> str:
    """Return the only compatible bracelet, failing on inconsistent reports."""
    require(bool(cards), "no reports")
    n = len(cards)
    require(n >= 4 and n % 2 == 0, "need even size >= 4")
    require(all(len(c) == n and not set(c) - set("ct") for c in cards), "bad card")
    deck = tuple(sorted(map(bracelet, cards)))
    first = deck[0]
    pool = {first} | {bracelet(flip(first, i)) for i in range(n)}
    solutions = [w for w in pool if predicted(w) == deck]
    require(len(solutions) == 1, ("incompatible reports", cards, solutions))
    return solutions[0]


def read(text: str, keep_h: bool = False) -> str:
    """Require named carriers to be the two ring continuations in source order."""
    if keep_h:
        params = Chem.SmilesParserParams()
        params.removeHs = False
        mol = Chem.MolFromSmiles(text, params)
    else:
        mol = Chem.MolFromSmiles(text)
    require(mol is not None, text)
    ids = [a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 6]
    n = len(ids)
    frames = []
    stereo = Chem.BondStereo
    for i in range(0, n, 2):
        bond = mol.GetBondBetweenAtoms(ids[i], ids[i + 1])
        require(bond is not None, text)
        if bond.GetIsAromatic():
            frames.append("a")
            continue
        require(bond.GetBondType() == Chem.BondType.DOUBLE, text)
        tag = bond.GetStereo()
        require(
            tag
            in (stereo.STEREOZ, stereo.STEREOE, stereo.STEREOCIS, stereo.STEREOTRANS),
            (text, i, str(tag)),
        )
        left, right = bond.GetStereoAtoms()
        require(bond.GetBeginAtomIdx() == ids[i], (text, i, "reversed axis"))
        require(
            (left, right) == (ids[i - 1], ids[(i + 2) % n]),
            (text, i, "changed carriers"),
        )
        cis = tag in (stereo.STEREOZ, stereo.STEREOCIS)
        frames.append("c" if cis else "t")
    return "".join(frames)


def audit(n: int) -> None:
    """Every rotation is itself an indexed word in the same exhaustive table."""
    observed = {}
    changed = Counter()
    for letters in product("ct", repeat=n):
        word = "".join(letters)
        text, start = encode("CC" * n, word)
        require(start == 0, (text, start))
        raw = read(text)
        retained = read(text, keep_h=True)
        require(retained == word, (text, "H retained", word, retained))
        expected = flip(word, 0) if word.count("c") % 2 else word
        require(raw == expected, (text, "channel mismatch", word, raw, expected))
        observed[word] = raw
        changed[raw != word] += 1

    decks = set()
    for word in observed:
        cards = tuple(sorted(bracelet(observed[rotate(word, i)]) for i in range(n)))
        answer = recover(cards)
        require(answer == bracelet(word), (word, cards, answer))
        decks.add(cards)
    require(len(decks) == len(set(map(bracelet, observed))), "deck collision")
    multiplicities = Counter(observed.values())
    require(set(multiplicities.values()) == {2}, multiplicities)
    print(n, len(observed), changed[True], len(multiplicities), len(decks))


def main() -> None:
    print("RDKit", rdkit.__version__, "legacy", Chem.GetUseLegacyStereoPerception())
    require(
        Chem.GetUseLegacyStereoPerception(), "this replay uses legacy stereo perception"
    )
    print("axes words changed indexed_outputs recovered_bracelets")
    for bad in [[], ["cccc"] * 3, ["cccc", "cccc", "cccc", "tttt"], ["aaaa"] * 4]:
        try:
            recover(bad)
        except ValueError:
            continue
        raise AssertionError(("invalid reports accepted", bad))
    for n in (4, 6, 8, 10):
        audit(n)
    for word in ("ccct", "tcct"):
        text, _ = encode("CC" * 4, word)
        print(word, text, read(text), read(text, keep_h=True))
    # An aromatized input has no such fixed-Kekulé report. Never decode it.
    odd_control, _ = encode("CC" * 5, "ccccc")
    print("ten-carbon aromatic control", odd_control, read(odd_control))
    require(read(odd_control) == "aaaaa", "aromatic control changed")


if __name__ == "__main__":
    main()
