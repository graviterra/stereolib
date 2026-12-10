# The smallest all-reversal alkanes for one through fourteen old sites

For exactly *k* old constitutionally stereogenic sites, the minimum number of carbons is **7, 8, 12** for *k* = 1, 2, 3, respectively. For even *k* from 4 through 14 the minimum is **2*k* + 6**. For odd *k* from 5 through 13 it is **2*k* + 7**. Each old site must retain its four neighbours and their local spatial order, and its ligand rankings must be strict under Sequence Rule 1a in both constitutions. New stereocentres are allowed. The numerical exclusions below are exhaustive finite computations within those conditions.

The [hosting bound and minimum-skeleton obstruction](carbon-minimum.md) give the starting carbon counts. The [dense construction](dense-family.md) attains the stated counts for *k* ≥ 4. The seven- and eight-carbon examples are described in the [study overview](README.md). The exceptional three-site optimum introduces a different four-membered ring.

## A twelve-carbon witness for three reversals

Read the open chain as (Me)₂CH–CH(Me)–CH₂–CH(Me)–CH(Me)–Et. Join the central CH₂ to the methyl of the last CH(Me) before Et. To reproduce the graph with atom identities, use the consecutive backbone **4–0–1–11–2–3–8–10** and four pendant methyls **5 on 0, 6 on 1, 7 on 2 and 9 on 3**. The added bond is **9–11**. Each row lists the carbon neighbours in decreasing priority, with H last throughout.

| Old site | Open order | Closed order | Deciding comparison |
|---|---|---|---|
| 1 | 0, 11, 6 | 11, 0, 6 | Initially 11 is CH₂ and 0 is CH. After closure both are CH, and the ring children of 11 continue farther than the two methyls of 0. |
| 2 | 3, 11, 7 | 11, 3, 7 | Again 11 catches up from CH₂ to CH. Its child 1 supplies [C,C,H], ahead of both CH₂ children of 3. |
| 3 | 2, 8, 9 | 2, 9, 8 | Methyl 9 becomes ring CH₂. Its next carbon 11 outranks the terminal methyl 10 of the ethyl arm. |

At carbon 0 the two pendant methyls are identical in the open graph. The other undesignated carbons carry at least two hydrogens. The three listed sites are therefore all the old sites. Each ranking changes by a transposition for every choice of their hands. The [independent RDKit replay](../../../validation/ring-chronology/check_dense_carbon_closure.py) checks all eight assignments on this exact witness.

## Why the list of trees is complete

Write *u* for the number of branch vertices outside the *k* old sites, *q* for the number of quaternary carbons and *d* for the number of CH₂ carbons. The degree identity in the [hosting proof](carbon-minimum.md) gives *n* − 2*k* − 2 = 2*u* + *q* + *d*. The search takes the left side to be at most four. Its branch core has *k* + *u* vertices. Each end of the core is either outside the old set or needs a subdivision in one of its pendant arms to distinguish them. Thus the core has at most *u* + *d* ≤ 4 ends.

A core with two ends is a path. With three ends it has one three-way junction. With four ends it has either one four-way junction or two three-way junctions joined by a path. These are all possibilities by the same tree degree identity. The replay enumerates the positive arm lengths and, when present, the positive length between junctions. It assigns every possible set of *q* quaternary vertices, then attaches pendant carbons to give every core vertex the prescribed degree. It allows up to *u* exempt ends, places one subdivision on a pendant arm at each remaining end, and inserts all remaining degree-two vertices along arbitrary edges. Any target tree is generated this way. If fewer than *u* ends actually need exemption, the unforced subdivisions can still occur there. The initial pendant arms of an end are interchangeable, so fixing the first extended arm loses no shape.

The replay removes isomorphic trees by sorting each rooted tree's child encodings recursively and taking the smallest encoding over all choices of root. It retains a tree only if exactly *k* sites have strict open rankings. Each eligible bond joins two previously nonadjacent carbons with a spare hydrogen, neither an old site. All eligible **indexed bonds** on one copy of each unlabelled tree are tested, including bonds equivalent by symmetry.

For each old site, ligand keys compare successive spheres of atomic numbers, ordering sibling subtrees by their own sphere keys and keeping their contributions in parent order. Hydrogens have atomic number 1. Ring walks are independent, and an atom already visited on the same walk is represented by a terminal duplicate with three zero-valued phantom children. The calculation includes old sites outside the ring. Any tied site excludes the closure. For a strict order, the parity of the permutation from the open to the closed order tests reversal independently of the site's hand.

## Census

Each entry gives **open trees / eligible bonds / all-site successes**. For even *k* ≥ 4 the analytical obstruction already excludes 2*k* + 4 carbons. The carbon count 2*k* + 6 need only be searched for odd *k*, since the even dense family attains it.

| *k* | 2*k* + 5 carbons | 2*k* + 6 carbons |
|---|---|---|
| 3 | 3 / 76 / 0 | 14 / 449 / 1 |
| 4 | 5 / 167 / 0 | — |
| 5 | 5 / 212 / 0 | 37 / 1,902 / 0 |
| 6 | 7 / 367 / 0 | — |
| 7 | 8 / 507 / 0 | 81 / 6,037 / 0 |
| 8 | 10 / 754 / 0 | — |
| 9 | 11 / 972 / 0 | 154 / 15,642 / 0 |
| 10 | 14 / 1,433 / 0 | — |
| 11 | 15 / 1,760 / 0 | 269 / 35,663 / 0 |
| 12 | 18 / 2,400 / 0 | — |
| 13 | 20 / 3,006 / 0 | 439 / 73,561 / 0 |
| 14 | 23 / 3,871 / 0 | — |

Run `python3 validation/ring-chronology/check_low_excess_closure.py` for the default replay through *k* = 9. Add `--max-k 14` for the full table. The [replay](../../../validation/ring-chronology/check_low_excess_closure.py) uses only the Python standard library. The finite exclusion does not settle the minimum for every *k*.
