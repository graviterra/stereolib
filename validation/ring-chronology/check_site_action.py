"""Check the signed site classification, graph constructions and record readback.

Run without arguments for a JSON summary. With --export NEW_DIR also save
named problems and, for positive cases, the SMILES and verified site order.
"""

import argparse
import json
import sys
from collections import Counter
from itertools import permutations, product
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from frame_orbit import action
from site_action import Action
from site_skeleton import construct, read, realize


def generated(n, generators):
    """Close by ordinary permutations of n positive and n negative letters."""
    letters = (*range(1, n + 1), *range(-1, -n - 1, -1))
    maps = [dict(zip(letters, (*g, *(-x for x in g)), strict=True)) for g in generators]
    queue = [letters[:n]]
    seen = set(queue)
    for row in queue:
        for move in maps:
            other = tuple(move[x] for x in row)
            if other not in seen:
                seen.add(other)
                queue.append(other)
    return frozenset(seen)


def subgroups():
    """Adjoin each outside element, keeping actual subgroups, not conjugacy classes."""
    universe = {
        tuple(x * y for x, y in zip(p, signs, strict=True))
        for p in permutations((1, 2, 3))
        for signs in product((-1, 1), repeat=3)
    }
    trivial = generated(3, ())
    found = {trivial: ()}
    queue = [trivial]
    for rows in queue:
        for g in sorted(universe - rows):
            gens = (*found[rows], g)
            more = generated(3, gens)
            if more not in found:
                found[more] = gens
                queue.append(more)
    return found


def cubic_signs(H, lattice):
    """Test transitive three-port actions by cosets, without affine characters.

    A 2-group can just act by its prescribed sign. Otherwise an edge
    stabilizer must be a 2-group of index three. A permutation of the
    three cosets is odd precisely when it fixes exactly one of them.
    """
    for K in lattice:
        if 3 * len(K) != len(H) or len(K) & (len(K) - 1) or not K < H:
            continue
        odd = set()
        for g in H:
            images = {i: x for i, x in enumerate(g, 1)}
            images.update({-i: -x for i, x in enumerate(g, 1)})
            # hK fixed iff gh in hK. Count each coset |K| times.
            fixed = 0
            for h in H:
                inverse = {x: i for i, x in enumerate(h, 1)}
                inverse.update({-x: -i for i, x in enumerate(h, 1)})
                fixed += tuple(inverse[images[x]] for x in h) in K
            if fixed == len(K):
                odd.add(g)
        yield odd


def extensions(rows, gens, lattice):
    """Give the whole subgroup a fixed fourth CH, testing every sign character.

    On the original three sites a point stabilizer is always a 2-group.
    The fourth site exercises the transitive three-port criterion too.
    """
    signs = list(cubic_signs(rows, lattice))
    for choices in product((-4, 4), repeat=len(gens)):
        extended = [[*g, x] for g, x in zip(gens, choices, strict=True)]
        lifts = generated(4, extended)
        if len(lifts) != len(rows):
            continue  # the chosen signs do not define a character
        odd = {g[:3] for g in lifts if g[3] < 0}
        # For a 2-group the prescribed sign alone suffices.
        possible = len(rows) & (len(rows) - 1) == 0 or odd in signs
        group = Action({"sites": ["CH"] * 4, "generators": extended})
        report = group.report()
        cap = 3 if possible else 4
        assert set(group.rows) == lifts and report["minimum_heavy_degree_cap"] == cap
        assert report["site_orbits"][-1]["allowed_at_degree_three"] == possible
        yield cap


def check_record(group, expected, *, independent=False):
    metrics, smiles, order = realize(group, independent=independent)
    parsed = read(smiles, limit=len(expected))
    assert all(parsed[k] == v for k, v in metrics.items())
    assert (
        parsed["signed_group_order"]
        == parsed["uncoloured_group_order"]
        == len(expected)
    )
    assert tuple(parsed["sites"][i - 1] for i in order) == group.sites
    inverse = {i: j for j, i in enumerate(order, 1)}
    inverse.update({-i: -j for j, i in enumerate(order, 1)})
    assert {
        tuple(inverse[row[i - 1]] for i in order) for row in parsed["elements"]
    } == expected
    return metrics, smiles, order


def check_frames(smiles, sites, rows):
    """The frame-1 reader omits SP and works in its own canonical numbering."""
    measured = [i for i, k in enumerate(sites, 1) if k != "SP"]
    project = {i: j for j, i in enumerate(measured, 1)}
    project.update({-i: -j for j, i in enumerate(measured, 1)})
    expected = {tuple(project[g[i - 1]] for i in measured) for g in rows}
    frame = action(smiles, stated_tetrahedra=True)
    source = ["TH" if k in ("CH", "TC") else k for k in sites if k != "SP"]
    target = [k for k, _ in frame.frames]
    assert Counter(source) == Counter(target)
    gens = [
        tuple(-(j + 1) if bits & (1 << j) else j + 1 for j in perm)
        for perm, bits in frame.generators
    ]
    actual = generated(len(measured), gens)
    # Exhaust the type-compatible bijections, allowing no changes of hand.
    blocks = [
        (
            [i for i, v in enumerate(source, 1) if v == k],
            [i for i, v in enumerate(target, 1) if v == k],
        )
        for k in sorted(set(source))
    ]
    for images in product(*(permutations(dst) for _, dst in blocks)):
        p = {}
        for (src, _), dst in zip(blocks, images, strict=True):
            p.update(zip(src, dst, strict=True))
        p.update({-a: -b for a, b in p.items()})
        if {tuple(p[i] for i in g) for g in expected} == {
            tuple(g[p[i] - 1] for i in range(1, len(g) + 1)) for g in actual
        }:
            return
    raise AssertionError("no site numbering matches frame-1")


def exhaustive():
    lattice = subgroups()
    assert len(lattice) == 98
    degrees = Counter()
    sizes = Counter()
    extended = Counter()
    for rows, gens in lattice.items():
        data = {"sites": ["CH"] * 3, "generators": list(map(list, gens))}
        group = Action(data)
        assert set(group.rows) == rows
        report = group.report()
        assert report["realizable"]
        required = 3
        unseen = {0, 1, 2}
        for orbit in report["site_orbits"]:
            i = min(unseen)
            images = {abs(g[i]) - 1 for g in rows}
            unseen -= images
            H = frozenset(g for g in rows if abs(g[i]) == i + 1)
            assert len(H) & (len(H) - 1) == 0
            assert orbit["first_site"] == i + 1 and orbit["size"] == len(images)
            assert orbit["stabilizer_order"] == len(H)
            assert orbit["hand_reversible_at_site"] == any(g[i] < 0 for g in H)
            assert orbit["allowed_at_degree_three"]
        assert not unseen and report["minimum_heavy_degree_cap"] == required
        metrics, smiles, _ = check_record(group, rows)
        assert metrics["maximum_degree"] == required
        check_frames(smiles, group.sites, rows)
        degrees[required] += 1
        sizes[len(rows)] += 1
        extended.update(extensions(rows, gens, lattice))
    assert extended == {3: 292, 4: 30}
    return {
        "subgroups": len(lattice),
        "by_order": sizes,
        "by_minimum_degree": degrees,
        "fourth_site_characters_by_minimum_degree": extended,
    }


def translations(H, K):
    """Regular F3^4 plus coset actions modulo two coordinate subspaces."""
    gens = [[], [], [], []]
    offset = 1
    for omitted in ((), H, K):
        axes = [i for i in range(4) if i not in omitted]
        points = list(product(range(3), repeat=len(axes)))
        lookup = {x: i for i, x in enumerate(points, offset)}
        for j, gen in enumerate(gens):
            for x in points:
                y = tuple((v + (i == j)) % 3 for v, i in zip(x, axes, strict=True))
                gen.append(lookup[y])
        offset += len(points)
    return {"sites": ["CH"] * (offset - 1), "generators": gens}


def examples():
    # Name, input, order, realizable, sharp degree cap (CH only).
    for n, sign, cap in ((5, 1, None), (6, 1, 3), (6, -1, 4), (9, 1, 4), (27, 1, 4)):
        cycle = [*range(2, n + 1), 1]
        if n == 5:
            yield "C5-free", {"sites": ["CH"] * n, "generators": [cycle]}, 5, True, 3
        name = f"C{n}-" + ("fixed" if sign == 1 else "flip")
        data = {"sites": ["CH"] * (n + 1), "generators": [[*cycle, sign * (n + 1)]]}
        yield name, data, n, n != 5, cap
    for n in (4, 5, 6):
        for twist in (False, True):
            sign = -1 if twist else 1
            gens = [
                [sign * i for i in (2, 1, *range(3, n + 1))],
                [sign ** (n - 1) * i for i in (*range(2, n + 1), 1)],
            ]
            name = f"S{n}-" + ("twisted" if twist else "plain")
            cap = None if n == 6 else 3 if twist else 4
            yield (
                name,
                {"sites": ["CH"] * n, "generators": gens},
                factorial(n),
                n < 6,
                cap,
            )
    kinds = ["CH", "TC", "DB", "TB", "OH", "SP"]
    yield (
        "mixed-pairs",
        {
            "sites": kinds * 2,
            "generators": [[-7, -8, -9, -10, -11, 12, -1, -2, -3, -4, -5, 6]],
        },
        2,
        True,
        None,
    )
    yield (
        "mixed-tied",
        {
            "sites": ["CH", "TC", "TB", "OH", "SP", "SP"],
            "generators": [[-1, -2, -3, -4, 6, 5]],
        },
        2,
        True,
        None,
    )
    yield (
        "mixed-tied-DB",
        {
            "sites": [*kinds, "SP"],
            "generators": [[-1, -2, -3, -4, -5, 7, 6]],
        },
        2,
        True,
        None,
    )
    for name, H, K in (
        ("complementary", (0, 1), (2, 3)),
        ("staggered", (0, 1), (1, 2)),
        ("equal", (0, 1), (0, 1)),
        ("nested", (0, 1, 2), (0, 1)),
        ("nested-reversed", (0, 1), (0, 1, 2)),
    ):
        yield f"F3-4-{name}", translations(H, K), 81, True, 4


def named(folder):
    costs = {
        "C9-fixed": (3, 3),
        "C27-fixed": (12, 12),
        "F3-4-complementary": (54, 54),
        "F3-4-staggered": (27, 54),
        "F3-4-equal": (27, 54),
        "F3-4-nested": (36, 63),
        "F3-4-nested-reversed": (36, 63),
    }
    results = {}
    for name, data, size, ok, cap in examples():
        group = Action(data, limit=size)
        expected = generated(len(group.sites), data["generators"])
        assert len(expected) == size and set(group.rows) == expected
        report = group.report()
        assert report["realizable"] == ok and report["minimum_heavy_degree_cap"] == cap
        info = {"order": size, "realizable": ok}
        if folder:
            path = folder / name
            path.mkdir()
            (path / "problem.json").write_text(json.dumps(data, indent=2) + "\n")
        if not ok:
            try:
                construct(group)
            except ValueError:
                pass
            else:
                raise AssertionError(f"accepted forbidden stabilizer in {name}")
        else:
            metrics, smiles, order = check_record(group, expected)
            info.update(metrics)
            if cap is not None:
                assert metrics["maximum_degree"] == cap
            if name in costs:
                sharp, independent = costs[name]
                assert report["minimum_quaternary_carbons"] == sharp
                assert metrics["quaternary_carbons"] == sharp
                alt, _, _ = check_record(group, expected, independent=True)
                assert alt["quaternary_carbons"] == independent
                info["independent_quaternary_carbons"] = independent
            # Ordinary perception can discard a redundant double-bond relation.
            if name in {"C6-fixed", "C6-flip", "mixed-pairs", "mixed-tied"}:
                check_frames(smiles, group.sites, expected)
            if folder:
                (path / "record.smi").write_text(smiles + "\n", encoding="ascii")
                (path / "site-order.json").write_text(json.dumps(order) + "\n")
        results[name] = info
    return results


def guards():
    axis = r"C12=C3\CCCC4CCC(CC(C(CC4)CCC3)CCC/1)CCC"
    assert read(axis + r"\2")["sites"] == ["DB"]
    try:
        read(axis + "/2")
    except ValueError as exc:
        assert "contradictory" in str(exc)
    else:
        raise AssertionError("accepted contradictory carriers")
    cases = [
        ([], [], 1),
        (["CH"], [[True]], 1),
        (["CH"], [[0]], 1),
        (["CH", "CH"], [[1, -1]], 2),
        (["CH", "TC"], [[2, 1]], 2),
        (["SP"], [[-1]], 2),
        (["CH", "CH"], [[-2, 1]], 3),
    ]
    for sites, gens, limit in cases:
        try:
            Action({"sites": sites, "generators": gens}, limit=limit)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid or oversized action {sites}, {gens}")
    return len(cases) + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="NEW_DIR")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    if args.export:
        try:
            args.export.mkdir(parents=True)
        except OSError as exc:
            parser.error(str(exc))
    print(
        json.dumps(
            {
                "rejected_inputs": guards(),
                "three_sites": exhaustive(),
                "examples": named(args.export),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
