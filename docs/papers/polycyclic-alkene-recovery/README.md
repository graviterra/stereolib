# Which ring histories must a ligand comparison remember?

A cyclopropyl substituent can reverse the result of an alkene priority test that works on every admitted monocycle. The decisive difference can be arbitrarily distant even with exactly two rings. A direct comparison remains possible. A reader can forget the earlier part of the path each time it crosses an articulation into a new ring system, while retaining enough information to tell *which earlier atom* a ring closure represents.

## Where the methyl comparison still works

For a monoalkene with otherwise single bonds, the [previous theorem](../alkene-tetrahedral-transfer.md) transfers each independently rooted exterior-ligand ranking to a saturated graph bearing methyl at both former alkene carbons. The [extension and proof](../polycyclic-alkene-transfer.md) allow arbitrarily many rings on one side of an endpoint comparison, provided the rival is an ordinary acyclic ligand entered across a bridge. This includes tree-substituted spiro pairs and the nonbridgehead endpoints of tree-substituted theta graphs. At a theta bridgehead, the note gives additional sufficient conditions. These guarantees concern the winner and its first unequal Rule 1a sphere.

## An arbitrarily late reversal with two rings

Use the numbering in the [molecule generator](../../../validation/ring-chronology/check_polycycle_methyl_counterexample.py). Its first ring is 0=1–3–2–0. Ring atom 0 also bears a substituted cyclopropyl group attached at 5, with ring bonds 5–6–7–5. Keep the remaining carbon branches as drawn in the PDF and listed in the generator. Compare arm 2 with arm 5 at focus 0.

The constitutional keys tie through sphere IV. In one matched group at sphere V the alkene supplies two terminal carbon copies, while the cyclopropyl arm supplies a methyl and a terminal carbon copy. The cyclopropyl arm wins. On dimethyl saturation the first group now ties. A later group in the same sphere compares three real methyls on arm 2 with two methyls and a closure duplicate on arm 5. Arm 2 wins. This is a strict reversal of the original two physical ligands.

Insert *k* methylenes into each of 0–2 and 0–5. Each arm now starts with the same unbranched chain. Removing the focus leaves the two arms in different components. No exploration below either old attachment can enter the new stem again as a real path. Returning to the attachment within its own rings would already end at a duplicate. At the old attachment the incoming carbon is excluded just as before. The identical methylene prefixes shift the first difference by precisely *k* spheres in each structure. Thus the strict reversal occurs at *k* + 5 for every *k* ≥ 0, with ring sizes *k* + 4 and three. Moving methyl 8 from 6 to 5 leaves the atom inventory and cycle count unchanged and gives arm 5 the win already at sphere *k* + 2 in both graphs. The change lies outside any prescribed fixed-radius neighborhood of the alkene when *k* is sufficiently large. No such neighborhood alone can decide whether the methyl test is valid across this bicyclic class.

At *k* = 4 the alkene ring has eight atoms. The fresh comparison gives **E for the ring-cis drawing and Z for ring-trans**. RDKit 2025.09.6 retained both inputs through directional SMILES and gave those letters. Stock Centres 1.0 separately checked all 56 specified pairwise winners at *k* = 0 through 12 and 20. The sphere numbers were checked on separately constructed original and saturated atom trees. No physical synthesis or smallest counterexample is claimed.

## How the direct reader works

The [implementation](../../../tools/polycyclic_alkene_priority.py) supports neutral fixed-valence H, C, N, O, F, divalent S, Cl, Br and I with localized single, double and triple bonds. It reads a tetrahedral carbon with four single bonds or a specified noncumulative carbon double bond. It opens each alkene end independently. Geometry must be supplied separately by the molecular record.

The ranking is limited to atomic-number Rule 1a and the ring-duplicate comparison in [pinned Centres 1.0](https://github.com/SiMolecule/centres/blob/aaed608ee1d917fcd5f72964d9ca6227bd790804/core/src/main/java/com/simolecule/centres/rules/Rule1b.java). At that second stage, a ring duplicate precedes a non-ring-duplicate occurrence, and between two ring duplicates the earlier corresponding ancestor wins. This is a named software convention. See also the [Blue Book, P-92](https://iupac.qmul.ac.uk/BlueBook/P9.html) and [Hanson et al.](https://doi.org/10.1021/acs.jcim.8b00324). A tie through these two stages remains unresolved. Isotope masses, stereochemical sequence rules, delocalized bond representations, non-tetrahedral centres and complete preferred names are outside this calculation. Counting hypothetical occurrences does not assert that a production labeler would construct them.

**Why earlier history can be discarded.** Partition the undirected molecular graph into its vertex-biconnected blocks, with each bridge a one-edge block. Two different blocks can meet only at an articulation. After a simple path enters a new block through atom *a*, any route back to an earlier block would first have to revisit *a*. Keep *a* at the start of the new path. A return to it generates a duplicate and terminates immediately. Every other closure within the block is detected by keeping the ordered path since *a*. Two occurrences with the same such path consequently have the same possible outward branches, including duplicate atoms. Excess bond order supplies its terminal copies at the corresponding real parent independently of that path history.

**Why the second rule still works.** At a common comparison sphere *t*, let a duplicate point to its earlier atom in sphere *h*. Smaller *h* is exactly equivalent to larger *t* − *h*. This difference is the length of the simple cycle closed by that edge. The cycle belongs to one block, so its length is available from the retained ordered path even when two routes reach the articulation at different global depths. Sibling comparisons also begin at equal depth. A ring-duplicate flag alone, or a rule preferring the shorter return cycle, fails on the [matched cage and cyclic pendant family](../polycyclic-alkene-rule1b.md).

**Why the calculation does not need exponentially long sphere rows.** Reuse a state for each distinct ordered path in the active block. Its outgoing edges point to other states or terminal entries carrying element and closure span. Each state is stored with a pointer to its path prefix. Process one sphere at a time. To order atomic-number rows at the next depth, sort children by their preceding full prefix order, form the tuple of their last-row ranks, and replace equal tuples by the same ordered integer. Pair this new row rank with the preceding full prefix rank. Children tied at an earlier depth can exchange positions without changing any earlier row. Fixed width three and zero padding preserve the parent blocks. For Rule 1b apply the pinned shallow and deep child comparisons in their specified order, keeping the complete Rule 1a priority for sibling ordering. Counting successors with multiplicity gives the exact size of the corresponding unfolded pair or quartet of arms, excluding the focus and phantom padding.

For a fixed entry atom, simple paths in a block of cycle rank *b* ending at a given vertex number at most $2^b$. The symmetric difference from a reference path belongs to its binary cycle space; distinct simple paths with those endpoints have different edge sets. The block-cut tree fixes the entry atom. This bounds real states in terms of the sizes and individual ranks of the blocks. A chain of cycles has linearly many state and edge records, even as its number of physical paths grows exponentially. Exact multiplicity integers can occupy more than a constant number of bits per state. The reader builds the state graph before inspecting the first sphere. A dense individual block can remain expensive. The default 100,000 distinct states per focus is an explicit refusal threshold, not a guarantee about runtime or bytes used.

## A late decision with 261 rings

Begin with the matched cage and three-ring pendant at *k* = 3 in the [Rule 1b family](../polycyclic-alkene-rule1b.md). In each of the two bonds from the focus to those ligands insert *g* successive four-membered rings. Each ring has adjacent entry and exit carbons. The two directed routes from entry to exit have lengths one and three. Both continuations reach the same next block at different depths.

The two underlying Rule 1a ligand trees tie. In the unextended structure the first unequal closure origins are in sphere seven. Each added pair of rings delays the earliest such comparison by two spheres along the shorter route. Before then all corresponding branches match. Along the longer route the difference appears later and favours the same cage. In the inserted ring the direct exit carbon has two forward carbon neighbours, while the first carbon of the three-edge route has one, so the shorter route keeps its position in the sibling order. The first deciding sphere is $7+2g$.

The combined occurrence count obeys $T_0=134$ and $T_{g+1}=2T_g+40$. Each inserted four-membered ring contributes its entry carbon and H plus nine occurrences on each of its two routes before the next block, including the return duplicate on each route. There are two arms. At *g* = 128 the graph has 2,628 explicit atoms and 261 rings counted by cycle rank. The reader resolves the comparison at sphere **263**. Its **1,840 stored states** represent **59,209,131,844,243,292,642,627,181,693,127,668,793,304 occurrences** for this endpoint. The exact count was checked as $174\cdot2^{128}-40$. The large calculation uses the recurrence and compressed reader. The whole expanded graph was not independently generated at that size.

## Exactly how branching changes an oligosaccharide comparison

Use unmodified cyclic aldohexopyranoses connected as a residue tree. Each child C1 donates through oxygen to C2, C3, C4 or C6 of its parent. Every acceptor is used at most once. Use ordinary explicit hydrogens and allow any epimers or anomers. At **C1 of the cyclic reducing end**, let $d(v)$ be the depth of residue $v$. The number of non-phantom occurrences in its four fully expanded arms is

$$45+43\sum_{v\ne\mathrm{root}}2^{d(v)}.$$

One free residue contains 24 atoms with H. Outside its six-membered cycle the focus itself carries one H and one OH, accounting for three atoms. The other 20 atoms each occur on both ring arms. Two return duplicates give $3+40+2=45$. In a nonroot residue entered through the glycosidic oxygen, its C1 and H contribute two occurrences and the other 20 atoms still occur twice with two return duplicates. Replacing one terminal hydroxyl H with that 44-occurrence branch therefore adds 43. Each path from the reducing end to an incoming residue has two choices of traversal in each earlier sugar ring, regardless of the acceptor slot. Thus that replacement occurs $2^{d(v)}$ times. Summing leaf additions proves the formula.

For this implementation the exact number of stored states is **$16n+2$** for *n* residues. Each ring contributes ten states for its five nonentry atoms in both directions. There are *n* − 1 entry states for the other anomeric carbons. The *5n* + 1 off-ring heavy atoms each have a single bridge-entry state. All H share one terminal state and all ring duplicates share one carbon state with closure span six. These counts concern the full expansion at one focus. The [separate four-bond theorem](../ring-and-pendant-recovery/README.md) bounds the information actually needed to rank its ligands.

| 127 residues, at reducing C1 | Unfolded occurrences | Stored states |
|---|---:|---:|
| Linear 1→4 chain | 7,316,070,888,800,176,964,462,554,059,783,016,546,263 | 2,034 |
| Perfect binary tree, slots 4 and 6 | 234,825 | 2,034 |
| Four acceptor slots filled breadth first | 54,053 | 2,034 |

The linear chain uniquely maximizes the count up to the choice of linkage slots, giving $43\cdot2^n-41$. At most four children fit on each residue. Filling shallow levels first minimizes the sum of the increasing weights $2^d$. If the occupied levels through *h* are full and *m* residues remain on the next level, the minimum is $45+43(\sum_{d=1}^h8^d+m2^{h+1})$. Thus even the minimum full count grows on the order of $n^{3/2}$ for this family, while the stored state count is linear.

## Reproduction and source checks

With Python 3.11, RDKit 2025.09.6 and assertions enabled, run from the repository root or extracted archive:

```sh
python validation/ring-chronology/check_polycycle_methyl_counterexample.py
python validation/ring-chronology/check_polycyclic_alkene_priority.py
python validation/ring-chronology/check_glucan_block_counts.py
python validation/ring-chronology/check_block_priority_molecules.py --export-centres observations-to-check.tsv
```

The reader is available as `python tools/polycyclic_alkene_priority.py SMILES`. Use `--bond INDEX` to select a carbon double bond in a polyene, or `--atom INDEX` for a tetrahedral carbon. A missing descriptor can mean absent input geometry or unresolved priority; the reported senior atoms or tetrahedral ordering distinguish these cases. A state-limit failure is raised separately.

The saved [PubChem structures](pubchem.json) supply 29 specified tetrahedral carbons and three assigned double bonds across [cholesterol](https://pubchem.ncbi.nlm.nih.gov/compound/5997), [stigmasterol](https://pubchem.ncbi.nlm.nih.gov/compound/5280794), [prednisolone](https://pubchem.ncbi.nlm.nih.gov/compound/5755), [cholecalciferol](https://pubchem.ncbi.nlm.nih.gov/compound/5280795) and an unconfigured [alpha-pinene record](https://pubchem.ncbi.nlm.nih.gov/compound/6654). We retrieved the structure fields on 9 December 2026 and compared freshly assigned intact RDKit labels with our calculated labels, including after atom renumbering. No missing geometry was supplied from a compound name. The tetrahedral replay includes 96 further tagged alcohol inputs whose cage-versus-pendant order first differs at Rule 1b.

Use Java 17, with `CP` pointing to compiled [Centres core commit aaed608](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804) and Guava 13.0. The following commands compare each physical ligand pair against the stock fresh-root implementation. The supplementary TSV contains 48 matched-family fixtures. The larger TSV generated above queries the Python predictions on independent Java comparisons.

```sh
mkdir -p tmp/polycycle-classes
javac --release 17 -cp "$CP" -d tmp/polycycle-classes validation/ring-chronology/{CentresProbe,PolycycleAlkenePriorities,PolycycleMethylReversal,PolycycleStageOracle}.java
java -cp "tmp/polycycle-classes:$CP" PolycycleAlkenePriorities
java -cp "tmp/polycycle-classes:$CP" PolycycleMethylReversal
java -cp "tmp/polycycle-classes:$CP" PolycycleStageOracle < observations-to-check.tsv
java -cp "tmp/polycycle-classes:$CP" PolycycleAlkenePriorities --tsv > reproduced-fixtures.tsv
cmp reproduced-fixtures.tsv docs/papers/polycyclic-alkene-recovery/centres-fixtures.tsv
```

Astra agents contributed the counterexample, the transfer proof, computational tests and adversarial review. Fable identified why the physical articulation must remain in the new block's path and challenged the use of local information for Rule 1b. The equal-sphere argument and two different routes to one articulation address that challenge for the pinned convention. These new results have written proofs and executable evidence, without a Lean proof or external nomenclature approval.
