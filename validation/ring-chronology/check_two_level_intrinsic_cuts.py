"""Exact checks for recovering a two-height cut from intrinsic distances.

Each registered subset has all its pair distances. Its measured squared
distances are scale times the known squared template distances, plus a common
positive excess across the cut. Scale and excess can vary from pose to pose.
No absolute coordinates or cross-pose registration of the spatial frame enter
the comparison. Run with ordinary Python 3.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product


def squared_distances(points):
    return {(i, j): sum((x-y)**2 for x, y in zip(points[i], points[j], strict=True))
            for i, j in combinations(range(len(points)), 2)}


def recover(template, measured, n):
    """Return scale, observable squared height gap, and bits relative to vertex zero."""
    pairs = set(combinations(range(n), 2))
    if n < 3 or template.keys() != pairs or measured.keys() != pairs:
        raise ValueError("need all registered pair distances of at least three vertices")
    if min(template.values()) <= 0 or min(measured.values()) <= 0:
        raise ValueError("squared distances must be positive")
    scale = min(Q(measured[p], template[p]) for p in pairs)
    excess = {p: measured[p] - scale*template[p] for p in pairs}
    nonzero = set(excess.values()) - {0}
    if len(nonzero) > 1:
        raise ValueError("no common squared height gap")
    bits = (False, *(bool(excess[0, j]) for j in range(1, n)))
    if any(bool(r) != (bits[i] != bits[j]) for (i, j), r in excess.items()):
        raise ValueError("positive excesses do not form a cut")
    # A constant pose has no cross-level pair to constrain the gap.
    return scale, next(iter(nonzero), None), bits


def must_reject(template, measured, n):
    try:
        recover(template, measured, n)
    except ValueError:
        return
    raise AssertionError("accepted distances outside the model")


def check_registered_subsets():
    points = [(Q(i, 5), Q(i*i + i, 7)) for i in range(8)]
    # Also test a translated and sheared template, registered with its own distances.
    templates = (points, [(2*x+y+7, x-3*y-2) for x, y in points])
    total = 0
    for projected in templates:
        for n in range(3, 9):
            xy = projected[:n]
            template = squared_distances(xy)
            for tail in product((0, 1), repeat=n-1):
                bits = (0, *tail)
                pattern = sum(v << i for i, v in enumerate(bits))
                dilation = Q(3+pattern, 7)
                height = Q(n+pattern, 9)
                # Obtain measurements from Euclidean coordinates with rational offsets.
                xyz = [(dilation*x+11, dilation*y-5, height*b+Q(1, 3))
                       for (x, y), b in zip(xy, bits, strict=True)]
                measured = squared_distances(xyz)
                scale, gap, recovered = recover(template, measured, n)
                assert scale == dilation**2 and recovered == bits
                assert gap == (height**2 if any(bits) else None)
                h = [point[2] for point in xyz]
                # Every three-site subset already determines scale and its local cut.
                for sites in combinations(range(n), 3):
                    edges = list(combinations(sites, 2))
                    local_template = [template[p] for p in edges]
                    local_measured = [measured[p] for p in edges]
                    local_scale = min(m/d for m, d in zip(local_measured, local_template))
                    assert local_scale == scale
                    assert all((measured[i,j] > local_scale*template[i,j]) == (h[i] != h[j])
                               for i, j in edges)
                # All-pair recovery also supplies a connected reporting graph's
                # edge bits. Integrate just its path to recover labels up to complement.
                reconstructed = [False]
                for i in range(1, n):
                    cross = measured[i-1, i] > scale*template[i-1, i]
                    reconstructed.append(reconstructed[-1] ^ cross)
                assert tuple(reconstructed) == bits
                total += 1
    print(f"{total} cuts across two rational templates of sizes 3–8; every three-site subset "
          "recovers the pose scale and its complete cut.")


def check_boundaries():
    pairs = list(combinations(range(3), 2))
    template = dict.fromkeys(pairs, Q(1))
    must_reject(template, {pairs[0]: 1}, 3)
    must_reject(template | {pairs[0]: 0}, template, 3)
    must_reject(template, template | {pairs[0]: -1}, 3)
    must_reject(template, dict(zip(pairs, (1, 2, 3))), 3)
    must_reject(template, dict(zip(pairs, (1, 1, 2))), 3)
    # Two points, or just the two edges of a three-vertex path, can all cross.
    # Uniform measured ratios then fit both a constant and a nonconstant pose.
    d = Q(5, 3)
    flat_scale, split_scale, split_gap = Q(2), Q(1), Q(5, 3)
    assert flat_scale*d == split_scale*d + split_gap
    must_reject({(0, 1): d}, {(0, 1): flat_scale*d}, 2)
    flat = dict.fromkeys(pairs, Q(2))
    assert recover(template, flat, 3) == (2, None, (False,)*3)
    path = pairs[0], pairs[2]
    alternating = (0, 1, 0)
    assert all(2*template[p] == template[p] + int(alternating[p[0]] != alternating[p[1]])
               for p in path)
    print("Constant poses leave the gap unobserved; two vertices or path-only measurements "
          "can leave even the scale undetermined.")


def check_noise():
    # If each observed ratio D/d is within e of its true ratio, the minimum
    # is within e of scale. A threshold of 2e above the noisy minimum
    # separates cuts whenever delta/max(d) > 4e, without needing fitted scale.
    template = squared_distances([(0, 0), (1, 0), (0, 2), (3, 1)])
    edges = list(template)
    e, scale, delta = Q(1, 64), Q(11, 8), Q(3, 2)
    assert delta / max(template.values()) > 4*e
    for tail in product((0, 1), repeat=3):
        bits = (0, *tail)
        cut = tuple(bits[i] != bits[j] for i, j in edges)
        ratios = [scale + c*delta/template[p] for p, c in zip(edges, cut)]
        for errors in product((-e, e), repeat=len(edges)):
            noisy = [r+t for r, t in zip(ratios, errors)]
            minimum = min(noisy)
            assert abs(minimum-scale) <= e
            assert tuple(r > minimum+2*e for r in noisy) == cut
    print("Noisy ratio threshold checked at all signed error-box corners of a four-site template.")


def equilateral_alias():
    # An equilateral triangle has rational squared distances even without
    # rational Cartesian coordinates. These are measures on independent poses;
    # the three distances within a pose are observed simultaneously for the triple.
    d, scale, delta = Q(4), Q(5, 3), Q(7, 5)
    edges = list(combinations(range(3), 2))
    template = dict.fromkeys(edges, d)

    def triple(bits, factor):
        return tuple(factor*d + delta*(bits[i] != bits[j]) for i, j in edges)

    one_isolated = Counter({triple(bits, scale): Q(1, 3)
                            for bits in ((1, 0, 0), (0, 1, 0), (0, 0, 1))})
    constant = Counter({triple((0, 0, 0), scale): Q(1, 3),
                        triple((0, 0, 0), scale+delta/d): Q(2, 3)})
    assert one_isolated.keys().isdisjoint(constant)
    for law, n_e in ((one_isolated, 2), (constant, 0)):
        assert sum(law.values()) == 1
        for distances in law:
            _, _, bits = recover(template, dict(zip(edges, distances)), 3)
            assert sum(bits[i] != bits[j] for i, j in edges) == n_e
    def marginal(law, i):
        result = Counter()
        for distances, weight in law.items():
            result[distances[i]] += weight
        return result

    for i in range(3):
        assert marginal(one_isolated, i) == marginal(constant, i) == {scale*d: Q(1, 3), scale*d+delta: Q(2, 3)}
    print("Equilateral triene: each registered pair has the same two-point law "
          "(weights 1/3, 2/3); joint triples have disjoint supports, two E versus all Z.")


def graph_cuts(edges, n):
    """All edge words after fixing bit 0; collisions reveal disconnected vertices."""
    return {tuple(bits[u] ^ bits[v] for u, v in edges)
            for tail in product((0, 1), repeat=n-1) for bits in [(0, *tail)]}


@cache
def compatible_equations(equations):
    """Solve x*d + y*c = c' simultaneously, with x unrestricted and y > 0.

    Divide equality of the two measured vectors by the second positive gap.
    Then y is the ratio of gaps and x the signed scale difference. Every x
    is attainable by choosing a sufficiently large common positive baseline.
    This tests the original equations independently of graph or colour criteria.
    """
    d0, c0, other0 = equations[0]
    numerator = denominator = None
    for d, c, other in equations[1:]:
        a, b = d0*c - d*c0, d0*other - d*other0
        if not a:
            if b:
                return False
        elif numerator is None:
            if a*b <= 0:
                return False
            numerator, denominator = b, a
        elif a*numerator != b*denominator:
            return False
    return True


def same_readout(d, cut, other):
    equations = tuple(sorted(set(zip(d, cut, other, strict=True))))
    return compatible_equations(equations)


def sparse_prediction(d, cuts):
    full = (1,)*len(d)
    if full not in cuts:
        return False
    colours = set(d)
    if len(colours) == 1:
        return True
    return len(colours) == 2 and tuple(int(v == min(d)) for v in d) in cuts


def check_sparse_graphs():
    # Equal scales and positive gaps cannot identify two distinct cut supports.
    # Order the scales lambda < lambda'. On each edge the first cut must then
    # be one, so it is the bipartition. Subtract the two representations:
    # (lambda'-lambda)*d = delta - delta'*c'. Thus c' is empty for one length,
    # or precisely marks the shorter of two lengths. The constant all-one
    # alternative is the first cut again, so it supplies no ambiguity.
    graph_count = colourings = ambiguous = 0
    for n in range(2, 5):
        all_edges = list(combinations(range(n), 2))
        for m in range(n-1, len(all_edges)+1):
            for edges in combinations(all_edges, m):
                cuts = graph_cuts(edges, n)
                if len(cuts) != 2**(n-1):
                    continue
                graph_count += 1
                pairs = list(combinations(cuts, 2))
                for d in product((1, 2, 3), repeat=m):
                    predicted = sparse_prediction(d, cuts)
                    actual = any(same_readout(d, a, b) for a, b in pairs)
                    assert predicted == actual, (edges, d, predicted, actual)
                    if predicted:
                        # Construct one shared readout explicitly: first scale 1,
                        # second scale 2; a constant metric uses the empty cut.
                        largest, smallest = max(d), min(d)
                        other = tuple(int(x < largest) for x in d)
                        assert other in cuts and other != (1,)*m
                        gap2 = largest-smallest or 1
                        assert all(x + largest == 2*x + gap2*b for x, b in zip(d, other))
                    colourings += 1
                    ambiguous += predicted
    print(f"Sparse metric criterion agrees with rational linear feasibility for {colourings} "
          f"weighted instances on {graph_count} connected simple graphs with 2–4 vertices; "
          f"{ambiguous} instances admit a collision.")


def check_regular_polygons():
    # On a regular n-gon, squared chords are 4 R² sin²(pi*k/n). Their
    # equality and strict order match k for 1 <= k <= floor(n/2).
    # The criterion depends only on that order, not the numerical lengths.
    # Disconnected graphs cannot detect an independent component flip. A
    # connected graph with n-1 edges is a tree: every edge subset is a cut.
    for n in range(3, 13):
        star = [(0, j) for j in range(1, n)]
        trees = [star]
        if n <= 5:
            trees = list(combinations(combinations(range(n), 2), n-1))
        for edges in trees:
            d = tuple(min(j-i, n-j+i) for i, j in edges)
            cuts = graph_cuts(edges, n)
            if len(cuts) == 2**(n-1):
                assert sparse_prediction(d, cuts) == (n <= 5)
        # One extra edge closes a triangle, ruling out any all-crossing cut.
        edges = [*star, (1, 2)]
        d = tuple(min(j-i, n-j+i) for i, j in edges)
        assert not sparse_prediction(d, graph_cuts(edges, n))
    print("Regular polygon indexed words: minimum registered pair distances per pose "
          "are n for n=3–5 and n−1 for n≥6; stars and stars plus a triangle checked through n=12.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    check_registered_subsets()
    check_boundaries()
    check_noise()
    equilateral_alias()
    check_sparse_graphs()
    check_regular_polygons()
