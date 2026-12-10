# When two carbon roots recover all tagged hands on a saturated monocycle

A known monocyclic constitution with specified atom correspondence can admit a simple complete record of its tagged tetrahedral hands. The observations are uppercase **occurrence letters**, each supplied with its path in an opened digraph. A single root covers every eligible tag except possibly the root itself. A second cyclic carbon covers that last tag whenever the ring has another carbon. Independent stereogenic side chains are allowed.

## Constitution and hypotheses

Use the [rooted occurrence reader](../../tools/rooted_occurrence_certificate.py)'s monocyclic domain. The finite connected simple graph has exactly one cycle of length $n\ge3$, ordinary single bonds and ordinary isotope composition. Carbon is neutral and tetravalent, oxygen neutral and divalent, and H, F, Cl, Br and I monovalent. Hydrogens are explicit for ranking. The primary root is a carbon on the cycle. Only the specified local tetrahedral carbon hands vary. No geometric feasibility or isolation claim is needed.

At a tagged ring carbon require its two off-cycle ligand trees, including single hydrogen atoms where applicable, to be nonisomorphic as element-labelled rooted trees. At a tagged off-cycle carbon, orient the attached tree away from the cycle. Require its three outward ligand trees to be pairwise nonisomorphic in the same sense. The hypotheses concern constitution alone. In particular, outward trees distinguished solely by configurations farther down the branches do not qualify.

## What Rule 1a sees

Open the graph at the cyclic root $f$ by following each simple path until the next step would repeat an atom. A return to $f$ ends at a duplicate carbon bearing three zero placeholders. Forget edge orientations when rerooting this already opened tree to read a real occurrence. The four incident branches correspond individually to the four physical neighbour slots.

For each ligand use ordered atomic-number spheres, preserving parent groups as in the [constitutional key argument](unicyclic-constitutional-priority.md). Equality of these keys is equivalent to rooted element-labelled tree isomorphism in this domain. To see the reverse implication, reconstruct the ordered tree row by row. Each carbon takes three entries in the next row, each oxygen one, each monovalent atom and each zero none. The block of three zeros at a carbon identifies a duplicate, since every child of a real carbon has positive atomic number. The Rule 1a key thus detects whether a duplicate occurs and its distance. This argument uses the reader's reduced convention for terminal atoms. Their identical padding may be suppressed once corresponding parent labels agree. It does not rely on a subsequent rule preferring one type of duplicate.

The opened cycle is a path indexed $-n,-n+1,\ldots,0,\ldots,n-1,n$. Zero denotes the original root, and the endpoints are its two duplicates. Every interior position carries a real cyclic occurrence and the attached off-cycle trees at that occurrence. With only one physical cycle, an excursion into an attached tree can never return without immediate backtracking. There are no other duplicates.

* At a nonroot cyclic occurrence at distance $d$ from the root, $1\le d<n$, each cyclic branch contains exactly one duplicate. Their distances from the occurrence are $n-d$ and $n+d$. These differ even at the antipode of an even ring. Neither off-cycle branch contains a duplicate. Thus at a carbon all four Rule 1a keys are distinct exactly when the two off-cycle trees differ.
* At an off-cycle carbon occurrence, the inward branch toward the cycle contains both duplicates. Each of the three outward branches contains none. The inward key is distinct from each outward key, so all four are distinct exactly when the three outward trees are pairwise nonisomorphic. This applies also to tags on trees attached directly to the primary root.
* At the root itself, each cyclic branch contains a duplicate at distance $n$. Both cyclic keys differ from either pendant key. The cyclic branches may agree with each other. Their equal duplicate distances alone imply no ordering or tie.

These comparisons establish distinctness where asserted. In an asymmetrically substituted ring the direction of an inequality may already have been settled at an earlier sphere. The direction cannot generally be inferred from the nearer duplicate.

## Recovery and the second root

Fix a physical neighbour frame for each tagged carbon. At a strictly ranked occurrence the parity of the permutation to descending constitutional priority is known. In the reader's clockwise-bit convention the R bit is the exclusive-or of the physical hand and this parity. A single letter at that path therefore determines the indexed hand, independently of the other tags.

The full primary expansion reaches every physical atom. Under the stated hypotheses it supplies a strict occurrence of every tag other than a possibly tied primary root. If the root is untagged or strictly ranked, one expansion suffices. Otherwise choose any **different carbon on the cycle** as a second root. The primary root now has a nonroot cyclic occurrence and its two distinct pendant trees guarantee a strict reading there. The two expansions together recover every indexed hand. This is a sufficient bound on the number of roots over complete expansions. It makes no claim that one chosen arm covers every pendant or that two roots are always necessary.

If the ring has only one carbon, a second cyclic carbon is unavailable. The one-root conclusion still applies when that carbon is untagged or strictly ranked. The reader rejects a tag for which it cannot find a strict occurrence. Constitutionally indistinguishable outward branches, ties requiring later stereochemical rules, polycycles and multiple bonds fall outside this recovery guarantee. These path-addressed observations add information beyond ordinary final descriptor arrays.
