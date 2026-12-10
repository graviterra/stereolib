"""Count completions satisfying simultaneous tetrahedral descriptors on one ring."""

from collections.abc import Mapping

from partial_branched_ring_stereo import _Equations, _events, _frame


def _branches(events, desired, prefix):
    """Yield consistent affine systems, preserving disjoint first-true events."""
    system = _Equations()
    system.rows = prefix.rows.copy()
    for condition, alphabet, label in events:
        if (alphabet is None and desired is None) or (
            alphabet is not None and desired is not None and desired in alphabet
        ):
            child = _Equations()
            child.rows = system.rows.copy()
            if child.add_zero(condition ^ 1) and (
                alphabet is None or child.add_zero(label ^ alphabet.index(desired))
            ):
                yield child
        if not system.add_zero(condition):
            break


def joint_descriptor_count(pairs, clockwise, requests):
    """Count labeled physical parity completions matching a mapping of site to output.

    Site indices are zero-based. None in requests asks for a tied/absent descriptor.
    Omit an index to leave its output unrestricted.
    """
    sides, parity, unknowns = _frame(pairs, clockwise)
    if not isinstance(requests, Mapping):
        raise ValueError("Expected a mapping of site indices to descriptors")
    queries = []
    for site, desired in requests.items():
        if type(site) is not int or not 0 <= site < len(sides):
            raise ValueError("Expected a zero-based ring site index")
        if desired not in (None, "R", "S", "r", "s"):
            raise ValueError("Expected R, S, r, s or None")
        events = tuple(_events(site, sides, parity))
        queries.append((events, desired))
    queries.sort(key=lambda q: len(q[0]))
    # Iterators preserve depth-first traversal without a Python recursion limit.
    stack = [iter((_Equations(),))]
    total = 0
    while stack:
        system = next(stack[-1], None)
        if system is None:
            stack.pop()
        elif len(stack) > len(queries):
            total += 1 << (unknowns - len(system.rows))
        else:
            events, desired = queries[len(stack) - 1]
            stack.append(_branches(events, desired, system))
    return total
