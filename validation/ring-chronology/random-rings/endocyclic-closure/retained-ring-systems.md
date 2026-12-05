# Fluorenylide and the seventh phenalenylide vacancy

Cahn, Ingold and Prelog assign the fluorenylide vacancy to position 9 when the two benzenoid rings are preserved. In their discussion of phenalenylide they allow seven equally weighted positions. The same paper says the conventions apply to substituted residues. These two examples test both the calculation of vacancy sites and the choice of which rings to preserve. [Cahn, Ingold and Prelog (1966), pp. 393–394](https://doi.org/10.1002/anie.196603851)

## Calculating the sites for specified ring systems

The public Lean function `ringRetainedVacancySites` takes a bonding graph, the distinct atom indices of its conjugated component, and a list of subsets of those atoms to match internally. To test a vacancy it removes that vertex, discards bonds whose ends differ in membership in any specified subset, and looks for a perfect matching. It rejects a vacancy inside a specified subset. The subsets may overlap. [Public entry point](../../../../TetraStereo/Engine/PublicAPI.lean) · [Implementation](../../../../TetraStereo/Engine/RingMancudePositions.lean)

Lean proves an equivalence for every symmetric adjacency relation on a list of distinct atoms. A site is returned exactly when the remaining atoms can be paired with adjacent partners, every prescribed subset keeps all its partners inside itself, and the site lies outside those subsets. The converse uses the fact that the partner of a partner is the original atom, so an atom outside a closed subset cannot be paired with one inside it. Removing constraints can only enlarge the set of sites. [Proof and finite cases](../../RetainedRingMatchings.lean)

## A descriptor controlled by the fluorenylide bridge

In fluorenylide, four of the 22 bond arrangements retain both outer six-membered rings. All four put the vacancy at the bridge carbon, conventional position 9. The constructed carbinol joins that carbon and a cyclopentadienide carbon to the same OH-bearing stereocenter. Each attachment presents two real carbon neighbors in sphere II. The third entry decides the result. The vacancy shares and labels for the fluorenylide bridge are derived from the graph. The cyclopentadienide value is the one illustrated by IUPAC. [Molecular replay](../../FluorenylVacancyReplay.lean) · [Blue Book P-92.1.4.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.1.4.4)

| Weighting | Bridge vacancy share | Bridge duplicate | Cyclopentadienide duplicate | Senior arm | Fixed drawing | Mirror |
|---|---:|---:|---:|---|---|---|
| Preserve both benzenoid rings | 1 | 0 | 24/5 | Cyclopentadienide | R | S |
| Give all 22 whole forms equal weight | 4/22 | 54/11 | 24/5 | Fluorenylide | S | R |

The molecular replay takes each of the 22 fluorenylide drawings independently against all five cyclopentadienide drawings. For each pair it also reverses bond-record order and every bond direction. It checks both vacancy sets from the written graph, atomic labels, valence, the first deciding sphere, strict four-ligand order and both hands. The geometry is a constructed test fixture. The fused-ring descriptor uses the stated weighting in the validation reader. [Replay source](../../FluorenylVacancyReplay.lean)

## Why maximizing saturated hexagons fails

Phenalenylide has three six-membered faces meeting at the central carbon. The central site and six peripheral sites each admit a vacancy in an unrestricted matching. When the central carbon is left out, both alternating matchings on the twelve-membered perimeter remain possible. Requiring even one of the three hexagons to be saturated excludes the central site. Maximizing the number of saturated faces keeps two faces and returns only the six peripheral sites. That algorithm therefore cannot recover the published seven-site convention. [Kernel-checked counterexample](../../RetainedRingMatchings.lean) · [Original paper](https://doi.org/10.1002/anie.196603851)

The 1974 IUPAC recommendations direct readers to the original papers, particularly the 1966 paper, for complex cases. The 2013 Blue Book cites the historical CIP papers and illustrates vacancy averaging on a simple five-membered ring. Hanson and coauthors discuss the unresolved choice of weights in its Rule 1a guidance. These sources support the historical test cases. The present evidence still leaves open how to identify the primary ring systems for an arbitrary fused ion under modern preferred-name rules. [IUPAC 1974, appendix 2](https://publications.iupac.org/pac/1976/pdf/4501x0011.pdf) · [Blue Book P-92](https://iupac.qmul.ac.uk/BlueBook/P9.html) · [Hanson et al. (2018)](https://doi.org/10.1021/acs.jcim.8b00324)
