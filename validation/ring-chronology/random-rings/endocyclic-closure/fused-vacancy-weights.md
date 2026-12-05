# Which indenyl ligand wins at a carbinol center?

Cahn, Ingold and Prelog explicitly discuss the indenylide ion. Their 1966 convention (c) gives priority to retaining the benzenoid system and places the vacancy at positions 1 and 3. For phenalenylide they describe seven possible sites and assign equal weight to them. The 2013 Blue Book works through cyclopentadienide, where each possible vacancy occurs in exactly one of five Kekulé drawings. That example alone cannot distinguish counting sites from counting drawings. Hanson and coauthors also identify the choice of weights as an open interpretive question in their discussion of Rule 1a. [Cahn, Ingold and Prelog (1966)](https://doi.org/10.1002/anie.196603851) · [Blue Book P-92.1.4.4](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.1.4.4) · [Hanson et al. (2018)](https://doi.org/10.1021/acs.jcim.8b00324)

## A fixed drawing with opposite assignments

The constructed carbinol bears OH, H and two indenyl anions. One ligand attaches through site 1, adjacent to a ring junction. The other attaches through site 2, between sites 1 and 3. For the local graph numbering, take a nine-vertex perimeter numbered 0 through 8 and connect 0 to 4. The six-membered ring contains 0, 4, 5, 6, 7 and 8. The test fixes the directions of the four bonds at the carbinol and uses explicit hydrogens. [Molecular replay](../../IndenylVacancyReplay.lean)

| Rule for the vacancy | Duplicate at site 1 | Duplicate at site 2 | First deciding sphere | Senior indenyl arm | Fixed drawing | Reflection |
|---|---:|---:|---|---|---|---|
| Give every feasible vacancy site equal weight | 16/3 | 16/3 | III | 1 | S | R |
| Give every full Kekulé drawing equal weight | 54/11 | 60/11 | II | 2 | R | S |
| Preserve the six-membered benzenoid ring before averaging | 3 | 6 | II | 2 | R | S |

Deleting sites 0 through 8 in turn leaves **1, 2, 1, 2, 1, 1, 1, 1, 1** perfect matchings. To preserve the benzenoid ring, require three of its internal edges in the matching. Four drawings survive, two with vacancy 1 and two with vacancy 3. This derives the two historical positions directly from the graph. At equal site weights, both attachments initially present two real carbons and the same duplicate. At sphere III the site-1 arm reaches the more heavily branched junction. [Kernel-checked counts](../../FusedVacancyWeights.lean)

Each arm independently takes all eleven bond arrangements. The replay checks all 121 pairs in both bond-record orders, reversing every recorded bond direction as well. For each weighting it checks molecular valence, strict ligand order, the first deciding sphere, the descriptor and its reflection. The weights are explicit inputs to a validation reader using the engine’s occurrence traversal and tetrahedral geometry. The carbinol and its coordinates are constructed test inputs. A present-day preferred-name assignment for this dianion still needs source adjudication. [Replay](../../IndenylVacancyReplay.lean)

## When counting sites and counting drawings agree

For a connected carbon system with one vacancy in this model, write c for the number of perfect matchings after deleting a given site, T for the sum of those counts and K for the number of sites with positive counts. The whole-form vacancy share is c/T. The equal-site share is 1/K at a feasible site and zero elsewhere. A carbon with share p gives its duplicate atomic number 6(1 − p). Lean proves that both rules give identical labels everywhere exactly when every positive c satisfies Kc = T. A reversal of vacancy-share order reverses duplicate priority. [General theorem](../../FusedVacancyWeights.lean)

Phenalenylide exposes a further distinction. The deletion counts in the test graph are **0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 2**. The seven feasible sites have the same 36/7 duplicate under equal-site weighting, reproducing the historical value. Under whole-form weighting the six eligible peripheral sites give 51/10 and the central site gives 27/5. The six ineligible sites give 6 under both rules. RDKit's resonant-component accumulator uses a shared fraction across a recognized component. Applied to the entire thirteen-carbon graph its formula yields 72/13. This last number is an inference from the accumulator, conditional on component recognition. [Graph and counts](../../FusedVacancyWeights.lean) · [RDKit implementation](https://github.com/rdkit/rdkit/blob/master/Code/GraphMol/CIPLabeler/Mancude.cpp#L262-L289)
