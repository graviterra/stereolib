# When a ring duplicate changes R/S and E/Z

Cahn, Ingold and Prelog describe five-membered pyrrolide, pyrazolide and imidazolide rings with one fifth of the phantom bond assigned to each possible vacancy site. Their equal division of the remaining share between the adjacent atoms gives a duplicate whose atomic number depends on both neighbors. [1966 paper, p. 394](https://doi.org/10.1002/anie.196603851)

For a simple cycle of length $2k+1$, suppose there is one vacancy, every site is eligible with equal weight and all remaining sites are paired by alternating double bonds. At a fixed atom one placement contributes zero. In exactly $k$ placements the double bond points left and in exactly $k$ it points right. The mean duplicate is therefore $k(Z_L+Z_R)/(2k+1)$. Lean derives the alternating partners from the placement constraints and proves the exact integer threshold by cross multiplication. Equal weights are a premise of the calculation. On equal-sized cycles, two attachments with the same pair of neighbor elements necessarily tie on this duplicate. [Lean proof](../../HeterocycleVacancyWeights.lean)

### A molecular comparison against boron

A ring attachment carbon and a competing tetrahedral carbon each present the same two real neighbor elements. The competing carbon also binds boron in B(OH)₂. This puts boron's atomic number 5 opposite the ring duplicate at the first difference in sphere II.

| Ring neighbors | Ring duplicate | Senior arm | Fixed carbinol geometry | F on the same side as the ring arm |
| --- | ---: | --- | --- | --- |
| C, C | 24/5 | Boron-bearing arm | R | E |
| C, N | 26/5 | Ring arm | S | Z |
| N, N | 28/5 | Ring arm | S | Z |

The replay constructs all ten placements of one or two nitrogens among the four sites other than the attachment carbon. It checks five charge and double-bond drawings, two bond-list orientations, and both a carbinol and an alkene. The 200 molecular inputs yield 1,000 site-label checks. A control holds the molecular graph fixed and supplies 24/5 at every ring site. It loses against boron in every pattern. Using the historical labels changes the result in the seven patterns with nitrogen beside the attachment. Mirroring the carbinol or exchanging the F and H sides at the alkene reverses the respective descriptor. [Molecular replay](../../AzolideBoronReplay.lean)

The public historical reader recognizes these five-membered C/N monoanions from the explicit molecular graph. Its E/Z entry point requires a neutral C=C whose removal separates its ends, two written single-bonded substituents per end, strict Rule 1a priorities and nondegenerate geometry. Lean proves invariance under exchanging the two endpoint arguments. Whether this vacancy weighting applies to other heterocycles or fused systems requires independent chemical justification. [Public API](../../../../TetraStereo/Engine/PublicAPI.lean) · [Endpoint theorem](../../../../TetraStereo/Engine/RingMancudePositions.lean)
