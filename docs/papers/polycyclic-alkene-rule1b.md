# A family of polycyclic alkene ligands separated by duplicate origins

Consider the neutral constitutional graph `C(cage)(pendant)=C(F)Cl`. At the left endpoint, give each ligand the same stem of *s* methylenes. At the end of the cage stem place a carbon A connected to another carbon B by three internally disjoint saturated paths, each of length *k* bonds. At the end of the pendant stem place a carbon P with three independent saturated paths of length *k*, each terminating at a carbon on its own *k*-membered ring. Complete carbon valences with ordinary hydrogen. Take *k* ≥ 3 and *s* ≥ 0. These graphs specify constitutions. The argument does not assume a feasible embedding or a synthesized compound.

**The cage is the senior physical ligand at the left endpoint under fresh-root Centres 1.0 Rules 1a and 1b.** The Rule 1a tie can be seen directly. Identify the three paths out of A with the three paths out of P. After *k* steps each path reaches a CH with two remaining carbon directions. On the cage both directions go back toward A along the other two bridges. On the pendant both go around the local ring. In either case each direction runs for *k* steps and ends in one duplicate carbon. All intermediate carbon and hydrogen branches match. This identifies the entire element-labelled ligand trees, including their parent boundaries. On each side all six duplicates occupy sphere 1 + *s* + 2*k* from the alkene endpoint.

Rule 1b distinguishes their corresponding real atoms. The six cage duplicates refer to A in sphere 1 + *s*. The six pendant duplicates refer to their local ring junctions in sphere 1 + *s* + *k*. The earlier origin wins every comparison. The other alkene end selects chlorine over fluorine by Rule 1a. The case *k* = 3, *s* = 0 retains the two carbon ligands of the [existing Blue Book alcohol reconstruction](../../TetraStereo/Examples/BlueBookRingDuplicate.lean). Varying *k* preserves the Rule 1a tie at increasing depth. A key that records only the closure flag and the sphere where it was encountered ties on the whole family. Preferring the shorter path **from the closing occurrence back to its ancestor** would select the pendant, reversing the fresh-root result.

## Why closure span survives a change in entry depth

For the pinned fresh-root comparison, a ring duplicate precedes a non-ring-duplicate at Rule 1b. Between two ring duplicates the smaller depth of the corresponding real occurrence wins. Let *t* denote the sphere of the duplicate occurrence and *h* the depth at which its target was already visited along this path. Give the ring duplicate the positive integer *t − h* and every other node zero. Among occurrences compared at the same *t*, the larger integer now wins. This includes a ring duplicate compared with a multiple-bond duplicate. The latter receives zero under the [pinned Rule1b implementation](https://github.com/SiMolecule/centres/blob/aaed608ee1d917fcd5f72964d9ca6227bd790804/core/src/main/java/com/simolecule/centres/rules/Rule1b.java).

The equal-sphere condition also holds for comparisons used to order siblings. Their starting occurrences share a parent. A recursive comparison examines corresponding child lists breadth-first. Before a pair of parents can enqueue children, their child counts must agree, or the comparison terminates at that pair. Thus the two queues advance in matching spheres. A shallow sibling sort compares children of one parent. A deep sibling sort starts another comparison at equal depth and the same argument applies by induction on remaining tree height. Rule 1a is unchanged. Every Rule 1b comparison used to choose a child, establish a parent ordering, or compare the two physical rays therefore retains its sign. This reasoning applies to physical rays from a fresh endpoint. It does not justify comparing different-depth occurrences in isolation or changing the active root of a previously grown digraph.

In a simple molecular graph the path segment from the earlier occurrence to its closing duplicate traces one simple cycle. All its edges lie in a single biconnected block. A state that keeps the **ordered suffix within that block**, including its entry vertex, can count the cycle edges locally. A longer path taken before entering the block increases both *t* and *h* by the same amount. The span is therefore unchanged. This is the information needed from the prefix for the Rule 1b ring mark. The unfolding must still keep the entry incidence and enforce the fresh-root multiple-bond exceptions when constructing the tree. Nothing here extends an alternative Rule 1b convention that also compares multiple-bond duplicates, numeric distances in a rerooted digraph, or later sequence rules.

To test this distinction, insert the same cyclobutane between the endpoint and the stem on each side. Enter the cyclobutane at one carbon and exit through a neighbouring carbon. The exit articulation is reached at sphere two by the direct bond and at sphere four by the other three edges. From the exit the same physical suffix can consequently be expanded at two different depths. The two sides have matching gate trees. Beyond either gate route the cage's ring origin still precedes its pendant counterpart at the corresponding depth. All gated fixtures retain the original physical winner.

## Executable check

[PolycycleAlkenePriorities.java](../../validation/ring-chronology/PolycycleAlkenePriorities.java) independently expands both physical rays from the molecular bond list. Its comparison retains parent groups and applies Rule 1a exhaustively before considering Rule 1b. The Rule 1b value distinguishes ring duplicates by the position of the actual earlier vertex in the active path. Bond duplicates have no ring-duplicate priority. A return across the double bond can generate both types at one parent. The test compares each stage's signed physical ray order against a separately initialized, unmodified Centres digraph rooted at the same endpoint.

| Test set | Fresh-root physical comparisons |
|---|---|
| *k* = 3 through 6, *s* = 0 through 2, both ligand insertion orders | 24 cage wins first decided by Rule 1b and 24 chlorine wins by Rule 1a |
| The same 24 fixtures with unequal-length routes through both cyclobutane gates | 24 further cage wins at Rule 1b and 24 chlorine wins by Rule 1a |
| Equal saturated bridges of lengths 2 through 6 joining the alkene endpoints | All 10 endpoint pairs tie through Rule 1b |
| 180 seeded endocyclic bridged draws with shuffled bond lists | All 360 strict endpoint orders agree |

With the repository's pinned Centres 1.0 cache already prepared and a JDK 17 or newer on PATH, run from the repository root:

```sh
mkdir -p tmp/polycycle-priority-classes
cp=.cache/centres10/classes:.cache/centres10/guava.jar
javac -cp "$cp" -d tmp/polycycle-priority-classes \
  validation/ring-chronology/CentresProbe.java \
  validation/ring-chronology/PolycycleAlkenePriorities.java
java -Xmx256m -cp "tmp/polycycle-priority-classes:$cp" PolycycleAlkenePriorities
```

For all 466 tested endpoints the ancestor-depth and closure-span encodings each agreed with the fresh Centres comparison at both stages. Append `--tsv` to the Java command to emit the 48 matched family fixtures as five tab-separated fields per line without a header. The fields are the case name, comma-separated atomic numbers, comma-separated `atom:atom:order` bonds, and two `root:rayA:rayB:winningAtom1a:winningAtomThrough1b` fields. Atom identifiers are zero-based and −1 denotes a tie.

This is a family argument and a finite comparison with the fresh-root implementation. It does not establish equivalence of the comparator for every polycycle, determine geometric realizability, or cover isotope and stereochemical tie breakers.
