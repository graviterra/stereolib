# One isotope reached by both ring ligands

A chemist can know, for each of two ligands, exactly how many times the same carbon-13 appears at every distance and still lack the information needed to assign priority. The ligand digraph preserves which parent presented each occurrence. The bicyclic diether below isolates the effect. A carbon cage gives a stronger failure of using the number of shortest paths as a vote.

## A distance profile that survives a reversal

Let the tetrahedral focus W bear F, Cl and two carbon neighbours U and V. Connect U and V along two more paths, U–O–A–CH₂–V and U–CH₂–B–O–V. Both A and B are methylenes. Insert the same number *g* ≥ 0 of methylenes on each of the four bonds flanking A and B. Leave other stereocentres unspecified. Exchanging U with V and A with B preserves the unmarked molecular graph. The two arms tie through constitutional priority.

Place one carbon-13 at A. From either arm, exactly two simple paths reach A. The direct path has length *g* + 3 from W. The longer path first goes through B to the opposite bridgehead, then back towards A, for a total of 3*g* + 7. Encountering W a second time terminates a path at a ring duplicate. Hydrogens cannot be internal vertices and neither can a terminal halogen. This gives equal counts of real enriched occurrences at every sphere. Placing the label at B produces exactly the same counts.

In either arm, however, oxygen precedes carbon at the fork in sphere two. In the oxygen branch the *U* arm encounters enriched A at sphere *g* + 3, while the *V* arm encounters ordinary B. With B enriched the reverse holds. This establishes insufficiency of the complete arm-by-arm distance counts at every *g*. It also gives the exact sphere of the decision.

## One shortest path outranks two

Use the same focus and replace the two polycyclic arms by a carbon cage. Connect U to X by two separate two-bond paths and to Y by one. Connect V to X by one and to Y by two. Each of the six paths has its own intervening methylene. With X enriched, U reaches it twice at sphere three, V once. Both arms tie constitutionally by the simultaneous exchange of U with V and X with Y.

Within either arm the methylene leading to its singly connected junction has higher priority than either methylene leading to its doubly connected junction. At sphere five from W the former has two continuations to real opposite bridgeheads. One of the latter's continuations has returned to its own bridgehead and ends in a duplicate. At sphere six the real carbon's children decide the Rule 1a ordering. Consequently the junctions compared first at sphere three under Rule 2 are ordinary Y from U and enriched X from V. **V wins**. This is a case in which resolving a constitutional branch order requires looking deeper than the isotope difference it subsequently orders.

At a fixed clockwise tetrahedral frame in neighbour order (U, V, F, Cl), the diether gives S with A enriched and R with B enriched. The carbon cage gives R with X enriched and S with Y enriched. Alternatively attach F and Cl to the far end of an exocyclic W=C double bond. The two opened arms from W remain unchanged, since the new atom can be reached from either arm only by a second visit to W. With U and Cl on the same side the respective alkene readings are Z/E and E/Z. The assignments refer to specified frames on model constitutions.

## Precedent and evidence

IUPAC P-92.3 illustrates isotope priority using monodeuterated ethanol, in which the deuterium and hydrogen are separate ligands. The cyclic constructions above compare two occurrences of the **same physical nucleus** reached along different paths. Parent precedence and the requirement to exhaust the constitutional rules before comparing mass are established parts of CIP. [IUPAC Blue Book, P-92.1.5 and P-92.3](https://iupac.qmul.ac.uk/BlueBook/P9.html)

Marshall and Lewellyn isolated two geometries of an alkene with identical bridges. Their footnote 8 explains the loss of that experimental distinction when ordinary E/Z is applied to equal bridges. Their bridges motivate the question of what changes when isotope substitution distinguishes two arms. The shared-isotope graphs and assignments here are calculations. [Marshall and Lewellyn, JACS 1977, 99, 3508–3510, footnote 8](https://doi.org/10.1021/ja00452a057)

From the repository root, run the [Python check](../../validation/ring-chronology/check_shared_isotope_paths.py) with RDKit 2025.09.6 and assertions enabled. This enumerates paths and compares actual molecular assignments. The [Java oracle](../../validation/ring-chronology/SharedIsotopePriorities.java) constructs its own explicit-hydrogen graphs and asks the unmodified Centres core for the physical U/V ordering at two rule stages. The observations cover *g* = 0, 1, 2, 4, the carbon cage, both focus types, and zero, one or two marked sites. The all-*g* result is the path proof above. The later [isotope-reader study](isotope-parent-horizon.md) implements Rule 2 and derives the earliest possible remote dependence. The linked original archive preserves the Rule 1b reader used for its prefix checks. [Pinned Centres source](https://github.com/SiMolecule/centres/tree/aaed608ee1d917fcd5f72964d9ca6227bd790804)

```sh
python3 validation/ring-chronology/check_shared_isotope_paths.py
mkdir -p tmp/isotope-classes
# CP contains the compiled pinned Centres core and Guava 13.0.
javac --release 17 -cp "$CP" -d tmp/isotope-classes validation/ring-chronology/{CentresProbe,SharedIsotopePriorities}.java
java -cp "tmp/isotope-classes:$CP" SharedIsotopePriorities
```
