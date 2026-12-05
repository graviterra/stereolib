# Pentalene diide lies outside the averages of ordinary bond drawings

Cahn, Ingold and Prelog prescribe one fifth of a phantom bond at each peripheral carbon of pentalene diide and two fifths at each junction. Each five-membered ring contributes its own fifth. A carbon duplicate consequently receives atomic number 24/5 at the periphery and 18/5 at a junction. The historical prescription gives a precise answer. Interpreting those numbers as frequencies of vacancies across whole Kekulé drawings leads to a contradiction. [Cahn, Ingold and Prelog (1966), p. 394](https://doi.org/10.1002/anie.196603851)

## A four-carbon test that any weighted ensemble must pass

Number the eight perimeter carbons 0 through 7 and join 0 to 4. Consider carbons 1, 3, 5 and 7. No bond joins two of them. Each ordinary drawing has three double bonds and two distinct vacant carbons. Its three double bonds can therefore cover at most three of the four selected carbons. Every drawing leaves at least one vacancy among them. Any normalized mixture with nonnegative weights must assign them at least one vacancy in total. All four are peripheral, so the historical convention assigns them only 4/5. [Kernel proof](../../FusedDianionMarginals.lean)

The same argument applies to any pair of simple odd cycles of lengths m = 2k+1 and n = 2l+1 sharing exactly one edge, with k,l at least one. Number the outer perimeter so the two junctions are even. There are k+l odd-indexed atoms and only k+l−1 double bonds in a two-vacancy drawing. The additive uniform extension assigns the odd atoms a total of k/m + l/n. Its shortfall from one is exactly 1/(2m) + 1/(2n). Lean proves that no probability distribution with arbitrary nonnegative real weights on the ordinary drawings reproduces these marginals. The arbitrary-size conclusion concerns the mathematical extension of the published five/five example. [General impossibility theorem](../../FusedDianionMarginals.lean)

For pentalene the shortfall of 1/5 is sharp even when choices of sites in the two rings can be correlated. With a uniform choice among the five ordered pairs (0,7), (1,0), (2,6), (3,4), (4,5), each ring visits each of its five sites once. Only (2,6) leaves a graph without a perfect matching. Lean checks the example and the lower bound on the weight of impossible pairs. [Sharp witness](../../PentaleneDiideReplay.lean)

## A tetrahedral assignment that distinguishes the conventions

The constructed carbinol bears OH, H, a peripheral pentalene-diide carbon and a cyclopentadienide carbon. Both arms initially present two real carbons and a duplicate. Under the historical convention the duplicate entries tie at 24/5. The pentalene arm then reaches a junction and wins at sphere III. Giving the twenty complete pentalene drawings equal weight makes its attachment vacant in six of them, lowering its duplicate to 21/5. The cyclopentadienide arm now wins at sphere II. [Molecular replay](../../PentaleneDiideReplay.lean) · [Blue Book cyclopentadienide example](https://iupac.qmul.ac.uk/BlueBook/P9.html#P-92.1.4.4)

| Rule | Senior arm | Fixed wedges | Reflected wedges |
|---|---|---|---|
| CIP 1966 additive convention | Pentalene diide | S | R |
| Equal weight on whole bond drawings | Cyclopentadienide | R | S |

The public functions `ringPentalene1966Arms?` and `ringPentalene1966Tetrahedral?` recognize the component from localized bonds, formal charges and written valence. They identify the two junctions and check that removing them leaves two three-carbon paths. At either drawn vacancy the reader adds the terminal duplicate with that site's label. The replay crosses all twenty pentalene drawings with all five cyclopentadienide drawings, reverses bond records and directions, and reflects the fixed geometry. Controls cover the other chord positions of the eight-membered perimeter. The carbinol is a constructed trianion. The original paper supplies the pentalene labeling convention, while the descriptor follows from applying it to the test geometry. [Public entry points](../../../../TetraStereo/Engine/PublicAPI.lean) · [Recognition and labeling](../../../../TetraStereo/Engine/RingMancudePositions.lean)

The proof rules out any universal algorithm that obtains these historical labels solely by weighting ordinary two-vacancy drawings. Extending the engine to further overlaps requires identifying which ionic ring systems contribute phantom bonds and their shares. Modern preferred-name coverage of arbitrary fused ions remains open. [Previous fused-monoanion results](retained-ring-systems.md)
