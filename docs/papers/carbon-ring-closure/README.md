# One ring-closing bond can reverse every existing R/S descriptor

In a family of ordinary hydrocarbons a single C–C bond can close a ring and reverse **every pre-existing R/S assignment**, with every old centre retaining its four immediate neighbours and their local spatial order. For **every positive integer k**, there is an alkane with exactly k old stereocentres for which all k letters reverse. This is a consequence of existing CIP Sequence Rule 1a. An explicit R/S label carried along unchanged through this graph edit would be wrong at every original site.

## Check it on two named compounds

Join the two methyl branches of [(3R,4R)-3,4-dimethylhexane](https://pubchem.ncbi.nlm.nih.gov/compound/14974679). With the same mapped geometry at both centres, the cyclobutane is [trans-(1S,2S)-1,2-diethylcyclobutane](https://pubchem.ncbi.nlm.nih.gov/compound/59469669). The two old centres are adjacent. At either, the other old centre is still first and H is still last. Before closure, ethyl outranks methyl. Afterwards, following the methyl-derived carbon now leads farther around the ring than following ethyl. Ranks two and three switch.

The [coordinate witness and public source records](../data/carbon-ring-closure/c8-witness.md) give both structures with all eight carbons and both stereocentre hydrogens held fixed. The other H atoms are implicit. Independent name parsing with OPSIN 2.10.0 and geometric assignment with RDKit agree. This is a graph edit and a naming result. No experimental reaction or physically relaxed geometry is asserted.

The choice of bond can address either mapped site. Label the old centres A and B, choose one terminal carbon on each side, and connect them.

| Arm chosen at A | Arm chosen at B | New ring size | A, B after closure |
|---|---|---:|---|
| methyl | methyl | 4 | S, S |
| methyl | ethyl | 5 | S, R |
| ethyl | methyl | 5 | R, S |
| ethyl | ethyl | 6 | R, R |

The two five-membered cases are identical stereoisomers after dropping the atom labels. C8 is the smallest acyclic alkane that can exhibit the two-centre effect. The path joining two constitutionally stereogenic carbons uses at least two atoms. At each end of the path two unequal off-path carbon branches use at least three more. Equality requires exactly the methyl and ethyl pair on both ends. A single-site change already occurs in C7 on closing a cyclopropane in 2,3-dimethylpentane.

## Why there is no upper bound

For any even ring size *n* ≥ 4, put methyl on every internal carbon of an *n*-carbon path and ethyl on both ends. Close the path by joining its end carbons, losing one H at each end. Write *d* for the distance of an internal focus to its nearer end. In the acyclic graph the nearer CH₂ end offers (C,H,H) while an internal CH offers (C,C,H). The arm toward the farther end wins at sphere *d* + 1. In the closed ring those groups tie. One sphere later the pendant ethyl on the near end offers (C,H,H) where an ordinary methyl offers (H,H,H). Both continuing backbone carbons offer (C,C,H). The nearer end now wins. The first difference precedes any return to a duplicate focus. Both long arms outrank methyl and H throughout.

This transposes a single pair of ligands at each of the *n* − 2 old sites for **every** mapped local-hand assignment. Both closure endpoints become new stereocentres, and their hands do not affect any of the switches. The largest replay of this series, a 128-membered ring, changed 126 R letters to 126 S letters. The replay exhausts all 340 mapped parity assignments at ring sizes 4, 6, 8 and 10. The proof also excludes any fixed-radius rule for assigning descriptors even in this restricted chemistry.

## Exactly any prescribed number

The [exact-count construction and proof](every-count.md) handles every positive integer k, including odd k. An alternating backbone with different end groups has exactly k old CH stereocentres. At each focus the inequalities deciding which arm wins are complementary before and after closure. The proof covers the antipodal case where both arms reach the same real carbon at once. The 256-membered-ring replay converts 127 R letters to 127 S letters. Tests cover 35 values of k and all 1,022 mapped hand patterns through k = 9.

## Subsequent results

The [fixed cyclopropane construction](remote-cyclopropyl.md) puts every stereocentre outside the new ring and permits arbitrary separation from it. When ring atoms may be old centres, the [dense family](dense-family.md) and [exhaustive census](low-excess.md) give minimum carbon counts through fourteen sites. The [companion note and replays](../ring-descriptor-completions/README.md) contain these extensions.

## Further ring results

- The [substituted cycloalkane calculation](../halocycloalkane-priority.md) returns R, S, r, s or equivalence at every ring carbon for arbitrary ring sizes and arrangements of H, methyl, amino, hydroxy, F, sulfanyl, Cl, Br and I as the single substituent alongside H. In an all-cis series, changing one F to Br changes every ring descriptor, including the lowercase ones. Seven IUPAC diagrams and a separate RDKit replay test the constitutional and stereochemical comparisons.
- For arbitrary alkyl branching with terminal halogens on a saturated carbon monocycle, the [constitutional comparison](../unicyclic-constitutional-priority.md) proves that the directions at a ring carbon tie under Rule 1a exactly when a reflection preserves the attached rooted trees. Later stereo rules can resolve a constitutional tie. This broader branching domain has a narrower assignment guarantee.

## Sources, attribution and reproduction

[IUPAC Blue Book, Chapter P-9](https://iupac.qmul.ac.uk/BlueBook/P9.html), especially P-92.1.4.3, P-92.1.5 and P-92.2.1, supplies the digraph and atomic-number rules. [Hanson et al. (2018)](https://doi.org/10.1021/acs.jcim.8b00324) discuss their algorithmic implementation. [Marshall and Lewellyn (1977), footnote 8](https://www.chm.bris.ac.uk/sillymolecules/between.pdf#page=2) motivates the project's earlier question about naming equal bridges at a double bond. Their betweenanene experiment concerns E/Z and does not report the saturated-carbon effects derived here. We have not established historical precedence for these constructions.

Fable independently derived the nearer-end reversal for the proposed even-ring family and identified the two new stereocentres. In a second exchange it proposed the seven-carbon witness and the six-membered retention control. The four-way atom-mapped comparison and the RDKit replays followed. These are proofs in prose with executable checks. No Lean certification or universal preferred-name claim is made.

From the repository or the extracted package root, run Python 3.11 with RDKit 2025.09.6 and assertions enabled.

```sh
python validation/ring-chronology/check_carbon_ring_closure.py
python validation/ring-chronology/check_every_carbon_closure_count.py
python tools/verify_c8_closure_geometry.py
python validation/ring-chronology/check_unicyclic_constitutional_priority.py
python validation/ring-chronology/check_halocycloalkane_priority.py
```

The C8 checker uses deposited OPSIN results offline. The optional argument `--opsin-jar /path/to/opsin.jar` repeats the parses with the pinned 2.10.0 jar.
