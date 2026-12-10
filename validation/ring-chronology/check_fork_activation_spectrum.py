"""Count fork gains and losses after flipping one fixed terminal hand."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from check_nested_twin_forks import CCW, label, labelled, molecule, term


def path_states(word: int, address: int, height: int) -> int:
    """Bit j records whether the two length-2**j daughter words differ."""
    states = 0
    for level in range(height):
        length = 1 << level
        block = word >> ((address // (2 * length)) * (2 * length))
        mask = (1 << length) - 1
        if block & mask != (block >> length) & mask:
            states |= 1 << level
    return states


def check_words(height: int) -> int:
    leaves = 1 << height
    total = 1 << leaves
    expected = {}
    # Each event records gains and losses in separate level masks.
    for events in product((-1, 0, 1), repeat=height):
        ways = 2 * prod(
            1 if event else (1 << (1 << level)) - 2
            for level, event in enumerate(events)
        )
        if ways:
            gain = sum(1 << level for level, event in enumerate(events) if event == 1)
            loss = sum(1 << level for level, event in enumerate(events) if event == -1)
            expected[gain, loss] = ways
    mean = sum(Fraction(1, 1 << (1 << j)) for j in range(height))
    for address in range(leaves):
        states = [path_states(word, address, height) for word in range(total)]
        counts = Counter()
        for word, before in enumerate(states):
            after = states[word ^ (1 << address)]
            gain, loss = after & ~before, before & ~after
            counts[gain, loss] += 1
            if gain == leaves - 1:
                assert word in (0, total - 1)
            if loss == leaves - 1:
                assert word ^ (1 << address) in (0, total - 1)
        assert counts == expected, (height, address, counts, expected)
        for side in (0, 1):
            assert (
                sum(pair[side].bit_count() * n for pair, n in counts.items())
                == total * mean
            )
    return leaves * total


def check_molecules(height: int) -> tuple[int, int]:
    leaves = 1 << height
    base = term((0,) * leaves)
    mol, _, sites = molecule(base, base)
    forks = {p: i for p, i in sites.items() if len(p) <= height}
    # Orient every fork before the edit, even when its daughters coincide.
    for node in forks.values():
        mol.GetAtomWithIdx(node).SetChiralTag(CCW)
    terminal = [sites["L" + format(i, f"0{height}b")] for i in range(leaves)]
    readings = []
    for word in range(1 << leaves):
        for i, node in enumerate(terminal):
            atom = mol.GetAtomWithIdx(node)
            atom.SetChiralTag(CCW)
            if word & (1 << i):
                atom.InvertChirality()
        g = labelled(mol)
        readings.append({p: label(g.GetAtomWithIdx(node)) for p, node in forks.items()})

    case_changes = 0
    for address in range(leaves):
        path = "L" + format(address, f"0{height}b")
        for word, before in enumerate(readings):
            after = readings[word ^ (1 << address)]
            state = path_states(word, address, height)
            next_state = path_states(word ^ (1 << address), address, height)
            for p, old in before.items():
                new = after[p]
                if not path.startswith(p):
                    assert (old is None) == (new is None), (height, word, address, p)
                    continue
                bit = 1 << (height - len(p))
                assert (old is not None, new is not None) == (
                    bool(state & bit),
                    bool(next_state & bit),
                )
                if old and new and old.isupper() != new.isupper():
                    case_changes += 1
    return leaves * len(readings), case_changes


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    edits = sum(check_words(h) for h in range(1, 5))
    molecular = [check_molecules(h) for h in range(1, 4)]
    transitions, case_changes = map(sum, zip(*molecular, strict=True))
    assert case_changes
    print(
        f"{edits} word edits; {transitions} RDKit edits; {case_changes} active-to-active case changes."
    )
