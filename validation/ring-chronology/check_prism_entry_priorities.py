"""Check the radius-five atomic-number proof for all regular noncubic prisms.

Numbers in reported FIFO rows are zero-based. At a truncated cut every new
boundary leaf has the same empty child row. Sorting children by their complete
Rule 1a words can only refine the order among children with identical
truncated words: induct on the truncation depth. Tied children have identical
level records through the cut, so permuting them preserves the prefix.
Consequently a first unequal sphere strictly before the artificial leaf rows
persists in every extension. Depths below count edges from the current focus.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_cage_isotope_activation import cage, prism
from isotope_priority_key import priority_keys
from mirror_cage_priority import mirror_cage_priority
from prism_isotope_sites import prism_isotope_sites


def original_tree(n, depth):
    """Open simple paths from carbon 0; keep the first repeated carbon as a leaf."""
    paths = [(0,)]
    tree = [[]]
    for node, path in enumerate(paths):
        v = path[-1]
        if v >= 2*n or v in path[:-1] or len(path) == depth+1:
            continue
        layer, j = divmod(v, n)
        neighbors = (layer*n + (j-1) % n, layer*n + (j+1) % n,
                     (1-layer)*n + j, 2*n + v)
        for w in neighbors:
            if len(path) > 1 and w == path[-2]:
                continue
            tree[node].append(len(paths))
            tree.append([node])
            paths.append((*path, w))
    return tuple(p[-1] for p in paths), tree


def radius_words(n, radius):
    # Redirection to the forward rail entry requires one extra original level.
    physical, tree = original_tree(n, radius+1)

    def at(focus):
        roots = [(focus, w, 1) for w in tree[focus]]

        def children(edge):
            parent, node, depth = edge
            if depth == radius:
                return []
            return [(node, w, depth+1) for w in tree[node] if w != parent]

        keys = priority_keys(roots, children, lambda e: (6 if physical[e[1]] < 2*n else 1,))
        return {physical[w]: key[0] for w, key in zip(tree[focus], keys)}

    entry = next(w for w in tree[0] if physical[w] == 1)
    return at(0), at(entry)


def winning_row(words, senior, junior):
    a, b = words[senior], words[junior]
    assert a[0] == b[0] == 6
    for i, (left, right) in enumerate(zip(a[1], b[1])):
        if left != right:
            # A genuine continuing carbon opens onto C,C,H; a return is terminal.
            assert left == ((6, 6, 1), (6, 6, 1)) and right == ((), ())
            return i
    raise AssertionError("Expected a strict atomic-number row")


def check_bound(n):
    # Ports 1 and n-1 are the two rails at 0. At entry 1 the parent,
    # continuing rail, and rung are 0, 2 and n+1, respectively.
    fresh4, entry4 = radius_words(n, 4)
    fresh5, entry5 = radius_words(n, 5)
    assert fresh4[1] == fresh4[n-1] == fresh4[n] > fresh4[2*n]
    assert entry4[0] == entry4[2] > entry4[n+1] > entry4[2*n+1]
    assert fresh5[1] == fresh5[n-1] > fresh5[n] > fresh5[2*n]
    assert entry5[0] > entry5[2] > entry5[n+1] > entry5[2*n+1]
    assert winning_row(fresh5, 1, n) == 14
    assert winning_row(entry5, 2, n+1) == 8
    assert winning_row(entry5, 0, 2) == (14 if n == 5 else 20)


def check_triangle():
    fresh3, entry3 = radius_words(3, 3)
    fresh4, entry4 = radius_words(3, 4)
    assert fresh3[1] == fresh3[2] == fresh3[3]
    assert entry3[0] == entry3[4] > entry3[2]
    assert fresh4[3] > fresh4[1] == fresh4[2] > fresh4[6]
    assert entry4[0] > entry4[4] > entry4[2] > entry4[7]
    assert winning_row(fresh4, 3, 1) == winning_row(entry4, 0, 4) == 8


def full_check(n, top, bottom):
    sites = prism_isotope_sites(top, bottom)
    _, mol = cage(*prism(n))
    for j, bit in enumerate(top + bottom):
        if bit == "1":
            mol.GetAtomWithIdx(j).SetIsotope(13)
    # The independent reader builds the full retained molecular tree, locates
    # a frame-reversing atom map and reads the two first auxiliary hands.
    for j in range(n):
        for root in (j, n+j):
            cert = mirror_cage_priority(mol, root)
            if j in sites.tied_columns:
                assert cert is not None and cert.descriptor == sites.lowercase_descriptor
            else:
                assert cert is None


def main():
    check_triangle()
    for n in (*range(5, 15), 101, 10_007):
        check_bound(n)
    # The cube has three equivalent fresh carbon ports. Its single-label
    # shell pattern is a separate result outside the noncubic prism theorem.
    fresh, _ = radius_words(4, 5)
    assert fresh[1] == fresh[3] == fresh[4]
    full_check(3, "010", "000")
    full_check(5, "01001", "10110")
    full_check(6, "101010", "010101")
    assert prism_isotope_sites("10000", "01000").lowercase_descriptor is None
    print("n >= 5: radius 5, fresh rails > rung, retained parent > rail > rung; s.")
    print("n = 3: radius 4, fresh rung > rails, retained parent > rung > rail; r.")
    print("Complete retained-tree Rule 5 molecular comparisons agree in all three controls.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
