"""Which signed permutations can a connected ring skeleton realize?

Input JSON: sites is a nonempty list of CH, TC, DB, TB, OH or SP.
Each generator is a signed list of ONE-based images. E.g. [-2, 1]
takes site one to site two with inversion, then two to one unchanged.
SP has no signed bit. CH has three heavy ports and TC has four.

The group is expanded explicitly. The limit is a computational guard.
With --export DIR build and reread a formal molecular example. Without it
only the standard library is needed. No assertion of physical feasibility.
"""

import argparse
import json
from collections import deque
from dataclasses import dataclass
from itertools import product
from pathlib import Path

PORTS = {"CH": 3, "TC": 4, "DB": 4, "TB": 5, "OH": 6, "SP": 4}
# A single hand-reversing exchange in the frame-1 reference order.
SWAP = {"CH": (1, 2), "TC": (0, 1), "DB": (0, 1), "TB": (0, 4), "OH": (0, 5)}


def compose(a, b):
    return tuple(a[i - 1] if i > 0 else -a[-i - 1] for i in b)


def expand(degree, generators, limit):
    """Enumerate the group, identity first. Generator images are signed."""
    if type(limit) is not int or limit < 1:
        raise ValueError("expected positive group limit")
    identity = tuple(range(1, degree + 1))
    rows = [identity]
    seen = {identity}
    for a in rows:
        for b in generators:
            c = compose(a, b)
            if c not in seen:
                if len(rows) >= limit:
                    raise ValueError("group limit exceeded, no classification")
                rows.append(c)
                seen.add(c)
    return rows


def restrict(n, primes):
    for p in primes:
        while n % p == 0:
            n //= p
    return n


def flip(kind, p):
    i, j = SWAP[kind]
    return j if p == i else i if p == j else p


@dataclass(frozen=True)
class Orbit:
    root: int
    kind: str
    sites: tuple
    stabilizer: tuple


class Action:
    """Finite typed signed action and index arithmetic on its elements."""

    def __init__(self, data, limit=256):
        if not isinstance(data, dict) or set(data) != {"sites", "generators"}:
            raise ValueError("expected exactly sites and generators")
        sites, gens = data["sites"], data["generators"]
        if (
            not isinstance(sites, list)
            or not sites
            or any(not isinstance(k, str) or k not in PORTS for k in sites)
        ):
            raise ValueError("invalid or empty list of sites")
        if not isinstance(gens, list):
            raise TypeError("expected list of generators")
        n = len(sites)
        for gen in gens:
            if (
                not isinstance(gen, list)
                or len(gen) != n
                or any(type(j) is not int for j in gen)
                or sorted(map(abs, gen)) != list(range(1, n + 1))
            ):
                raise ValueError("expected signed one-based permutation")
            for i, j in enumerate(gen):
                if sites[i] != sites[abs(j) - 1] or (j < 0 and sites[i] == "SP"):
                    raise ValueError(
                        "incompatible site types or square-plane inversion"
                    )
        self.sites = tuple(sites)
        self.rows = expand(n, gens, limit)
        self.all = tuple(range(len(self.rows)))
        index = {a: i for i, a in enumerate(self.rows)}
        self.mul = tuple(
            tuple(index[compose(a, b)] for b in self.rows) for a in self.rows
        )
        self.inv = tuple(row.index(0) for row in self.mul)
        self.orbits = []
        unseen = set(range(n))
        while unseen:
            i = min(unseen)
            members = tuple(sorted({abs(a[i]) - 1 for a in self.rows}))
            subgroup = tuple(g for g in self.all if abs(self.rows[g][i]) == i + 1)
            self.orbits.append(Orbit(i, sites[i], members, subgroup))
            unseen.difference_update(members)
        self.gens = self.basis(self.all)

    def basis(self, H):
        gens = []
        seen = {0}
        for h in H:
            if h in seen:
                continue
            gens.append(h)
            todo = deque(seen)
            while todo:
                x = todo.popleft()
                for k in gens:
                    y = self.mul[x][k]
                    if y not in seen:
                        todo.append(y)
                        seen.add(y)
        return tuple(gens)

    def cosets(self, H):
        """Represent each left coset by its least element index."""
        owner = {}
        for g in self.all:
            if g not in owner:
                for h in H:
                    owner[self.mul[g][h]] = g
        return owner

    def character(self, H, p, *, twist=None, vanish=()):
        """Solve a(gh)=a(g)+sign(g)*a(h) mod p by generator images.

        Return a transitive affine action on p letters, or None. Without a
        twist the zero fibre is a subgroup of prime index. With a twist
        and p=3 this enumerates all possible three-port representations
        of the prescribed parity, since AGL(1,3) is the full S3.
        """
        if len(H) % p:
            return None
        basis = self.basis(H)
        for digits in product(range(p), repeat=len(basis)):
            if not any(digits):
                continue
            images = {0: 0}
            queue = [0]
            for x in queue:
                sign = -1 if twist is not None and self.rows[x][twist] < 0 else 1
                for g, d in zip(basis, digits, strict=True):
                    y = self.mul[x][g]
                    value = (images[x] + sign * d) % p
                    if y not in images:
                        queue.append(y)
                        images[y] = value
                    elif images[y] != value:
                        break
                else:
                    continue
                break
            else:
                if len(set(images.values())) == p and all(
                    images[h] == 0 for h in vanish
                ):
                    return images
        return None

    def step(self, H, through=()):
        """One prime-index refinement. The optional constraint is used for abelian groups."""
        for p in (3, 2):
            image = self.character(H, p, vanish=through)
            if image:
                return tuple(h for h in H if image[h] == 0)
        raise ArithmeticError("no admissible subgroup refinement")

    def possible_three(self, orb):
        H = orb.stabilizer
        rest = restrict(len(H), (2,))
        if rest == 1:
            return True
        return rest == 3 and self.character(H, 3, twist=orb.root) is not None

    def shared(self):
        """Plan the sharp two-branch construction when the hypotheses apply."""
        tops = [o for o in self.orbits if len(o.stabilizer) > 1]
        if (
            set(self.sites) != {"CH"}
            or len(self.all) % 2 == 0
            or len(tops) == len(self.orbits)
            or len(tops) > 2
            or any(
                self.mul[i][j] != self.mul[j][i] for i in self.gens for j in self.gens
            )
            or any(restrict(len(o.stabilizer), (3,)) > 1 for o in tops)
        ):
            return None
        tops.sort(key=lambda o: -len(o.stabilizer))
        H, K = [o.stabilizer for o in tops] + [(0,)] * (2 - len(tops))
        common = tuple(i for i in H if i in K)
        total = 0
        for h, stop in ((len(H), 1), (len(K), len(common))):
            while h > 3 * stop:
                h //= 3
                total += len(self.all) // h
        return common, total

    def report(self):
        ch = set(self.sites) == {"CH"}
        rows = []
        for o in self.orbits:
            H = o.stabilizer
            rows.append(
                {
                    "kind": o.kind,
                    "first_site": o.root + 1,
                    "size": len(o.sites),
                    "stabilizer_order": len(H),
                    "hand_reversible_at_site": any(self.rows[g][o.root] < 0 for g in H),
                    "allowed": restrict(len(H), (2, 3)) == 1,
                    "allowed_at_degree_three": self.possible_three(o) if ch else None,
                }
            )
        ok = all(r["allowed"] for r in rows)
        shared = self.shared()
        return {
            "order": len(self.rows),
            "site_orbits": rows,
            "realizable": ok,
            "minimum_heavy_degree_cap": (
                3 if all(r["allowed_at_degree_three"] for r in rows) else 4
            )
            if ok and ch
            else None,
            "minimum_quaternary_carbons": shared[1] if shared is not None else None,
        }

    def requests(self, orb, common=None):
        """For each port orbit give its stabilizer and the terminal at each group element."""
        i, H, kind = orb.root, orb.stabilizer, orb.kind
        # A strictly nested lower terminal is attached to the existing
        # split on the higher branch. Its three role wires remain separate.
        nested = (
            common
            and len(H) > 1
            and H == common
            and any(len(o.stabilizer) > len(H) for o in self.orbits)
        )
        rotation = None
        if kind == "CH" and not nested:
            rotation = self.character(
                H, 3, twist=i, vanish=common if common and common != H else ()
            )
        routes = self.cosets(H)
        unseen = set(range(PORTS[kind]))
        while unseen:
            port = min(unseen)
            images = {}
            for h in H:
                if rotation:
                    sign = -1 if self.rows[h][i] < 0 else 1
                    images[h] = (rotation[h] + sign * port) % 3
                else:
                    images[h] = flip(kind, port) if self.rows[h][i] < 0 else port
            unseen.difference_update(images.values())
            K = tuple(h for h in H if images[h] == port)
            ends = []
            for g in self.all:
                t = routes[g]
                h = self.mul[self.inv[t]][g]
                dest = images[h]
                if self.rows[t][i] < 0:
                    dest = flip(kind, dest)
                ends.append((abs(self.rows[g][i]) - 1, dest))
            yield K, ends


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("--limit", type=int, default=256)
    parser.add_argument(
        "--export", type=Path, help="new directory for a molecular realization"
    )
    parser.add_argument(
        "--independent", action="store_true", help="disable merging equivalent subtrees"
    )
    args = parser.parse_args()
    try:
        data = json.loads(args.problem.read_text(encoding="utf-8"))
        group = Action(data, args.limit)
        report = group.report()
        if args.export and report["realizable"]:
            from site_skeleton import export

            report["molecule"] = export(
                group, args.export, independent=args.independent
            )
        print(json.dumps(report, indent=2))
    except (ValueError, TypeError, ArithmeticError, OSError, RuntimeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
