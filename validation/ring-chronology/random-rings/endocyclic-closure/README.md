# Endocyclic priority through the opposite alkene carbon

Reversing the C=C record in the saved 1-decylcyclodec-1-ene changes RDKit 2025.09.6 CIPLabeler's Z to E. All 58 atoms and their coordinates are identical. Jmol gives Z in both orders. For 1,2-didecylcyclodec-1-ene, a permutation exchanging the alkene carbons forces Z for the saved cis geometry and E for the saved trans geometry under every symmetry-preserving strict ranking. RDKit gives E and Z respectively in either bond order. [Coordinates and bonds](cases.jsonl) · [Independent readings](readers.tsv) · [Kernel witnesses](../../EndocyclicClosure.lean)

## The first difference in the decyl comparison

The alkene joins atoms 35 and 16. At 16, ring carbon 50 outranks hydrogen 56. At 35, ring carbon 30 and decyl carbon 38 tie through nine Rule 1a spheres. Sphere ten decides the result.

| Construction at 35 | Last ring occurrence | Ring children | Decyl children | Senior ligand | Saved geometry |
|---|---|---|---|---|---|
| Begin at 35 | Real carbon 16 | C, C, H | C, H, H | Ring | Z |
| Enter 35 from 16 | Terminal duplicate of 16 | 0, 0, 0 | C, H, H | Decyl | E |

In the first row the two carbons are copies of atom 35, one from ring closure and one from the double bond. In the second row the zeros are missing child slots. Lean checks both provenances and compares the actual complete molecular keys at spheres nine and ten. At every depth, adding the partner to the initial branch history yields exactly the atom-occurrence tree obtained by cutting the fresh branch at each first return to that partner, provided bond orders are ordinary. The latter hypothesis holds for hydrocarbons. [Molecular comparison](../../EndocyclicClosure.lean) · [General cut theorem](../../../../TetraStereo/Engine/RingEndocyclicCoreCut.lean)

For an unbranched ring path of k methylenes leading to the H-bearing opposite carbon, the fresh terminal row is [6,6,1] and the cut terminal row is [0,0,0]. A straight alkyl of length L has L−1 methylene rows followed by [1,1,1]. The theorem `straight_profiles` compares these profiles for every k and positive L. The alkyl loses throughout under the fresh construction. Under the cut construction it wins exactly when L > k. An r-membered ring of the specified form has k = r−2. The saved molecule has r = 10 and L = 10. [Profile theorem](../../../../TetraStereo/Engine/RingEndocyclicClosure.lean)

A branched substituent can also win under both histories. In the stored cyclooctene exocyclic-040, the pendant and the fresh ring branch still tie in sphere eight, including the two copies of the alkene carbon. The pendant wins in sphere nine. Under the cut construction it wins in sphere eight. The ordinary public endpoint returns E on these coordinates. [Molecular witness](../../EndocyclicClosure.lean) · [Replay](expected.tsv)

P-92.1.4.3 opens a multidentate ligand at its attachments to the stereogenic core, leaving one attachment per branch. Reading the whole C=C as the core gives the cut construction and E here. Starting independently at each carbon gives Z. The chapter's cyclic-ligand illustration uses a single-center core. An explicit worked priority comparison at a second atom of an alkene core would adjudicate the source interpretation. RDKit's implementation initializes a digraph at the first focus and changes its root for the second. The two mixed columns of the Lean diagnostic reproduce its observed orientation dependence. [IUPAC Blue Book P-92.1.4.3](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.1.4.3) · [RDKit Sp2Bond.cpp](https://github.com/rdkit/rdkit/blob/Release_2025_09_6/Code/GraphMol/CIPLabeler/configs/Sp2Bond.cpp#L72-L114)

## Where the ordinary E/Z endpoint can decide

The ordinary public endpoint `ringEndocyclicBondFromRaw?` publishes comparisons that agree across both end histories and retains an undetermined result whenever the two single-root calculations compete with a symmetry-preserving ranking. The earlier priority route is retained. Lean proves preservation of every successful earlier reading. `ringEndocyclicAnalysisFromRaw?` exposes the four readings when a single assignment cannot be certified. The diagnostic records the symmetry-constrained prediction together with the competing single-root calculations. Both entry points require the existing fully written neutral C/H monoalkene domain, verified monocyclic topology, the ring-size naming policy and consistent four-pair geometry for E/Z. [Public API](../../../../TetraStereo/Engine/PublicAPI.lean) · [Certificates](../../../../TetraStereo/Engine/RingEndocyclicClosure.lean)

The symmetry witness permutes every written atom, preserves elements and bond orders, exchanges both focus atoms, and maps their exterior ligands to corresponding ligands. If the ring ligands are both senior the measured configuration follows the ring pair. If the two pendant groups are senior the same configuration follows their pair. The theorem proves that these choices agree for any coordinates that pass the geometry test. This also explains why a test that only reverses the bond record misses the symmetric RDKit discrepancy. [Exchange and geometry proofs](../../../../TetraStereo/Engine/RingEndocyclicClosure.lean)

## Replay

The 56 records comprise eight encodings of the original decyl case, 46 chain-length and branching controls on 8-, 9-, 10-, 12- and 14-membered rings, and the two explicitly configured didecyl stereoisomers. The chain-length series uses seed 681241 plus its zero-based index. Case 039 used seed 148984 after its first embedding failed. The explicit cis and trans controls use seeds 108479 and 108478 respectively. The JSONL records contain the exact rounded coordinates used by all three readers.

Run `RandomRingReplay.lean --endocyclic-closure cases.jsonl` in the verified memory scope, with the full paths to the driver and fixture. Compare the result with expected.tsv. Its four columns are the original coordinates, reflection, reversed C=C record, and reversed record with reflection. A plain E/Z means both end priorities are invariant. For a verified exchange, the prefix and equals sign give the descriptor under transport of physical priority, followed by all four alternatives. For example, `sym-Z=Z/Z/E/E` records the opposite E produced by either shared root. A slash-separated tuple lists independent roots, both ends entered, shared root at the first end, and shared root at the second end. For Jmol and RDKit the same four presentations appear in each block of readers.tsv. Run `check_endocyclic_closure.py` in the pinned RDKit 2025.09.6 environment with `--lean-replay` pointing to the new diagnostic output and `--ordinary-replay` pointing to a `--endocyclic` replay of the same inputs. The checker regenerates the reference table and compares the independent and shared-root predictions with each reader in every view. The checker reverses just the double-bond tuple before generating the final two views. [Expected replay](expected.tsv) · [Replay driver](../../RandomRingReplay.lean) · [Independent checker](../../check_endocyclic_closure.py) · [Build guide](../../../../BUILDING.md)

All 224 Lean diagnostic readings completed. Eighteen records have invariant end priorities, 12 have an exchange certificate, and 26 expose competing assignments without an exchange certificate. The earlier endpoint assigned five records on these same coordinates. The ordinary endpoint now assigns all 18 invariant records, gaining 13 E/Z assignments. All 26 change RDKit descriptor when the bond record is reversed. All 12 exchange cases give the opposite descriptor to RDKit in both orders. Jmol agrees with the independent-end calculation in every record. The original 55-molecule endocyclic panel also retained all 55 bond readings and 153 tetrahedral-site readings in both coordinate views. These figures count stored test records, including deliberate re-encodings of the same molecule. [Original panel](../endocyclic/README.md)

An acyclic diol now isolates the target double-bond duplicate choice that changes two saved ring readings. A general rerooting theorem and independent Centres and Jmol results accompany the six original geometries and their mirrors. [Copy convention and replay](core-copy-reroot.md)

The cationic fluoro discrepancy now has a traced cause at the shared donor. Matched hydroxymethyl and methoxy controls test the information lost when the opposite alkene carbon is terminal. [Physical donor rays, interventions and equal-formula controls](partner-visibility.md)

A parameterized pair of ring families puts the first unequal donor atom at sphere 2n+8 while oxygen remains the senior ligand at the opposite alkene end. [Molecular construction and proof scope](partner-depth.md)

An unordered path certificate now connects the written carbon–hydrogen branches to the donor reader's complete Rule 1a layers. The accompanying molecular replay checks the physical occurrence reached by each arm. [Raw path and fork proofs](../../PartnerForkAssembly.lean) · Replay and scope (private checkpoint; not distributed)

The written haloalkyl generator has one independent cycle at every length. Both routes reach a real donor and close on a terminal copy of the original ring attachment. [Whole-family proof](../../PartnerRingTopology.lean) · Physical itineraries and checkpoint (private checkpoint; not distributed)

For the same family at every length, the hydrogen count at each owner now follows from the written atoms and bond orders. The expanded bond inventory identifies each hydrogen by its consecutive physical index. [Ownership proof](../../PartnerHydrogenChildren.lean) · Checkpoint and replay (private checkpoint; not distributed)

Both routes to the shared donor see the same physical hydrogen at depth *n*+6 for every length. Its contribution to the donor reader is exactly one Rule 1a entry. The complete hydrogen child list is also proved for every real heavy occurrence with a heavy parent and history. Proof and 96 directed readings (private checkpoint; not distributed)

The donor and remote comparison forks now have exact physical child inventories at every length. The production duplicate labeler removes the isolated double bonds from its resonance graph. At the far fork, oxygen precedes the growing carbon and the optional terminal carbon copy. Proof scope and 192 complete fork-order replays (private checkpoint; not distributed)

The authoritative tree and every directed constitutional component now exist at all lengths in the shared-donor family, including the incoming side under both copy policies. Production reader domain and checkpoint (private checkpoint; not distributed)

At every length the returned incoming and tether keys contain the real F or Br and Cl respectively at sphere `2*n+8`. The proofs track each labelled physical atom to its sorted location within its own key. All-length theorem, open address comparison and replay (private checkpoint; not distributed)

At every length in this family the two returned donor rays differ by sphere `2*n+8`. The bounded reader gives the earliest unequal sphere and its full Rule 1a order. Proof, replay and remaining exact-depth question (private checkpoint; not distributed)

For every member of the shared-donor family, mismatched copy treatment first decides priority at sphere `n+6`, at child slot two after `n+4` methylenes. Matched treatment ties through that sphere. Signed theorem, scope and replay (private checkpoint; not distributed)

All four physical haloalkyl arms now have complete Rule 1a keys at every length. In the matched partner fork assembled from these arms, the direct halogen decides at sphere `n+3` even when the oxygen-linked arm favors the other partner. Sorting proof, molecular replay and remaining donor question (private checkpoint; not distributed)

Both complete molecular partner keys now follow from the projected child inventories for every length. Matching the target copy to the remote bond moves the first difference at the partners from sphere 2 to sphere `n+3`. Physical fork identification, signed comparisons and replay (private checkpoint; not distributed)

At donor 2, the incoming and tether rays first differ at sphere `2*n+8` under matched copy treatment or `n+6` under mismatched treatment. Lean derives the full four-ligand order and proves when F/Br exchange reverses the donor hand on fixed coordinates. Exact donor theorem, information lower bound and molecular replay (private checkpoint; not distributed)

The alkene compiler's far-end oxygen reference and the geometry of the frame assembled from both molecular donor orders now hold for every ring length in the shared-donor family. The full compiler reproduces the exact frame at ring sizes 10, 14 and 20. Bond frame proof, copy-treatment comparison and replay (private checkpoint; not distributed)

At every length, each ring arm emits a single real donor record for carbon 2 at sphere `n+5`. Both have the same ranked address of `n+4` zero slots. Compiler census, address proof and replay (private checkpoint; not distributed)

Exchanging both ring arms and their materialized hydrogens proves the near-end constitutional and Rule 3 ties at every length. The written exterior order and singleton donor records now reduce whole-bond compilation to the two internal tetrahedral sorts. Exchange proof and full-plan controls (private checkpoint; not distributed)

For every ring size `2*n+10` in the shared-donor family, the two internal donor sorts and the complete copy-audit bond plan are now proved. Both target-copy treatments have a proved relationship on every coordinate map. Compiler proof and molecular controls (private checkpoint; not distributed)

On the saved coordinates and under matched copy treatment, a shared-donor ring of size `R = 2*n+10` requires exactly `R−2` addressed Rule 1a spheres to distinguish the two halogen placements. Through `R−3` spheres both donor approaches can present identical observations while the compiler assigns opposite descriptors. Exact threshold, coordinate witness and molecular replay (private checkpoint; not distributed)

For any properly indexed alkene face, one rational coordinate map measures the face and every four-distinct-atom donor simultaneously. It distinguishes every rejected pair of shared plans with the same indexed face, donor and four neighbours. With exact face planarity, such a pair can still be distinguished precisely when a donor neighbour lies outside the face. For all ring lengths of the two shared-donor scaffolds, the production certificate accepts exactly one halogen placement on each scaffold. General separation proof, public fallback and controls (private checkpoint; not distributed)

The production cut now has an exact graph criterion for every well-formed raw molecule and in-range seed. Both shared-donor scaffolds satisfy the full exocyclic-axis check after explicit hydrogen expansion for every ring size `2*n+10` and both halogen placements. Cut theorem, all-length molecular proof and replay (private checkpoint; not distributed)

Both shared-donor dications pass full public monoalkene admission at every ring size `R = 2*n+10`. On the saved coordinates the direct-Br placement gives seqTrans. For every coordinate packet the direct-F placement remains unassigned. Predicting the public reader from the addressed donor rows requires exactly R−2 spheres even with access to both π-copy treatments and both donor approaches. Public admission, sharp threshold and controls (private checkpoint; not distributed)

Keeping a target π copy only at the first or only at the second named endpoint makes the neutral fluoro ring's E/Z descriptor depend on endpoint order. The independent-switch experiment reproduces the two symmetric Lean readings in Centres. All four settings reproduce the five sequence-labelled Hanson records, although a trace confirms both copies were created in each of them under retention. Molecular counterexample, corpus audit and exact donor orders (private checkpoint; not distributed)

A direct Rule 1a calculation at either carbinol of an acyclic alkene distinguishes the two symmetric target-copy treatments. Lean proves that keeping both copies is the unique fixed endpoint convention passing this test and the neutral ring's endpoint-order test. Proof, ligand orders and chemical scope (private checkpoint; not distributed)

Two acyclic openings recover the occurrence-specific donor hands of the neutral fluoro ring. For the ten-membered direct-F dication, the independently ranked open donors give a bond plan provably equal to the retained plan on every geometry and seqTrans on the saved coordinates. Unmodified Centres gives S and R for the respective opened donors across both halogen placements at ring sizes 10, 16 and 22. Kernel proofs, external assignments and replay (private checkpoint; not distributed)

A finite sphere test now decides whether two strict four-ray nuclear-charge orders agree under a physical donor-neighbour correspondence. Lean proves the criterion on arbitrary supplied occurrence trees and gives a structural test for any two equal-length methylene arms ending in three-carbon and two-carbon forks, with a methyl-capped third arm. The dication replay checks both target-copy treatments at every internal arm cut for rings of size 10, 16 and 22. Proofs, exact horizons and replay (private checkpoint; not distributed)

At every ring size `2n+10` of the shared-donor dication family, either arm and every internal methylene–methylene cut gives a connected, acyclic methyl-capped control on the actual hydrogen-expanded records. The proof transports all surviving bonds and accounts for both cap carbons and their six hydrogens. Physical tree theorem and donor-order boundary (private checkpoint; not distributed)

The donor-rooted occurrence tree reaches both forks and the donor-side methyl cap at every permitted opening in that family. At the cap, Lean derives the two-sphere atomic-number observation [6] followed by [1,1,1] from the four incident physical bonds. Subtrees, exact depths and cap observation (private checkpoint; not distributed)

The independently opened donor order is now proved for every size, every internal arm cut and both halogen placements of the shared-donor dications. The two leading rays first differ at sphere n+6. Any pair of cuts gives the retained closed-ring plan on every geometry and seqTrans on the saved coordinates. All-cut theorem, alternative-copy comparison and independent replay (private checkpoint; not distributed)

The five internal methylene cuts of 1-butyl-2-fluorocyclooctane realize reversal, constitutional equality and preservation at one donor. A length theorem gives the first unequal Rule 1a sphere for any two recognized straight alkyl arms. Lean and Centres agree on 416 intact and opened controls. Proofs and molecular replay (private checkpoint; not distributed)

For an intact methylene ring of size R at a carbon donor, either direction outranks a straight alkyl arm of length L exactly when L < R. At a spiro donor joining two such rings the larger ring wins and equal sizes tie under Rule 1a. Lean derives the comparison from the written molecular graph and proves invariance under explicit zero-valued phantom children at ring closure. All-size proof and 1,080 independent comparisons (private checkpoint; not distributed)

With a fresh root at the substituted alkene endpoint, the written double bond and ring closure generate two carbon copies on return. For an H-bearing opposite carbon and simple methylene ring path, the ring wins against a straight alkyl arm at sphere min(R, L + 1). The proof now reaches the complete branch keys and the public endpoint-rooted geometry reader. Replaying the saved octyl and decyl rings and exchanging one endpoint's coordinates distinguishes the two histories on both faces. Graph proof, hypotheses and saved-molecule checkpoint (private checkpoint; not distributed)

For any hydrogen-complete saturated alkyl tree, its first carbon branch determines whether it outranks the simple methylene ring under fresh endpoint rooting. A methine coincident with the opposite alkene carbon requires one more sphere than a quaternary carbon. [Exact priority rule, molecular theorem and 364 controls](branched-alkyl-priority.md)

With alkyl groups on both ends of a methylene cycloalkene, the first near pendant fork and the forward carbon degree of the opposite alkyl attachment suffice at either end under fresh rooting. At a matched quaternary fork, the strongest child group decides. Moving one terminal methyl bond changes the eight-membered ring’s cis reading on the same 58 coordinates and makes the preferred reader abstain. [Rule, proofs and controls](dialkyl-priority.md)

The bond audit finds the first unequal sphere directly from the graph, including alternating rings where duplicate atomic labels may be fractional. Six comparisons reconstruct the production report on every coordinate set. [Kernel theorems and archived molecule replay](first-sphere-audit.md)

On a fused heterocycle the Blue Book’s printed local duplicate labels expose an error in the whole-matching average. The corrected comparison reverses the senior ligand and E/Z on a constructed alkene. [Proof, drawings and replay](mancude-positions.md)
