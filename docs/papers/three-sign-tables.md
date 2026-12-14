# The same four readings lead to 8, 12 or 16 signings

[Try all 256 tables](https://www.graviterra.org/stereolib#sl-three) · [Exact checker](../../validation/ring-chronology/check_three_sign_tables.py) · [All results](data/full-sign/reports/tables.json) · [Download the study](https://raw.githubusercontent.com/graviterra/stereolib/main/docs/research-notes/packages/full-sign.zip)

Three lamps each compare two signs. A lamp lights when the signs differ. Suppose the only readings we want are **000, 011, 101 and 110**. For each reading, list one signing and its opposite. Can homogeneous linear equations on the six signs give exactly those eight rows?

Fix the first sign in each displayed row to + by reversing the whole row if necessary. The first pair is now determined. At the other two pairs either orientation works, giving four choices per row and 4⁴ = 256 indexed tables. For each table, impose **every homogeneous linear equation** satisfied by its rows. This means intersecting their real span with the 64 possible signings. Any further homogeneous equation that kept the original rows would keep the whole span.

| How the six columns repeat up to sign | Tables | Dimension | Signings in the span | Readings and multiplicities |
| --- | ---: | ---: | ---: | --- |
| Triangle, three columns each used twice | 32 | 3 | 8 | All four even words twice |
| Split, one repeated column and four single columns | 192 | 4 | 12 | Two even words twice and two four times |
| Star, one column used three times and three single columns | 32 | 4 | 16 | All eight words twice |

**Only the triangle works exactly.** In the split case parity survives, yet two readings acquire extra explanations. In the star case every odd reading appears. The latter is a failure of this proposed table to specify a linear model, so it cannot be a counterexample satisfying the fully observed uniqueness hypotheses.

## Why there are exactly three cases

Multiply each of the six columns by its own value in the 000 row. This leaves all readings unchanged because the two factors at a site agree. Every column now starts with +. Encode the remaining entries by three bits, using 1 for −. There are eight possible column types.

Draw a vertex for each type and join the two types of each site. The three edge differences, computed by exclusive OR, are 011, 101 and 110 in some order. Each preserves the parity of its vertex type. Thus the vertices form two groups of four, the even and odd types. Within either group, two disjoint edges would have the same difference because all four vertices sum to zero. Our three differences are distinct.

If all three edges are in the same group, they meet pairwise. They form a triangle or share one vertex in a star. Otherwise two edges meet in one group and the third lies in the other. This is the split case.

The first column is fixed to type 000, which fixes the first edge. Each of the other edges has eight choices for its first endpoint, with its other endpoint determined. For each of these 8² arrangements there are four ways to undo the changes of sign at sites two and three. Of the 64 arrangements, 16 use only the first group. Eight of those have a common vertex, with two choices of endpoint on the first edge and two orientations at each remaining edge. The other eight form triangles. The remaining 48 are split. Multiplying by four gives the counts above.

## Why the spans differ

Distinct columns in one group are orthogonal as four-entry real vectors. They differ in exactly two positions. Thus in a triangle or star we can assign each distinct column type an arbitrary real value, repeating it wherever it occurs.

* In a triangle each value occurs twice. Choosing three independent signs gives eight signings, and every integer point has even sum.
* In a star the four types are independent. Four independent signs give sixteen signings. All eight readings occur because we can choose the central sign and then set the three leaves. A vector that is one at just one leaf and zero elsewhere is an odd integer point in the span.

For a split, call the shared column H and the other endpoints in its group A and B. Call the other edge C, D. As sign vectors their coordinatewise products satisfy **AB = CD** because the three edge differences sum to zero. This product takes + and − twice each. The column AC has an odd number of minus signs because A and C are in opposite groups. Hence AC is constant on one of the two levels of AB and varies on the other.

Write δ for the level where AC is constant and ε for that constant. The vector identity **A + δB = ε(C + δD)** holds on both levels. On the other level both sides vanish. This equation and equality of the two copies of H are the only independent equations. Indeed H, A, B are orthogonal, and C has dot product of magnitude two with each of the four types in their group, so it adds a fourth dimension.

Among six coordinates the two copies of H admit two joint choices. The remaining four signs must balance in a signed sum of zero, giving six choices. Thus there are twelve signings. The balance forces AB = CD and hence even readings. Fix the two readings adjacent to H and orient H positively. They fix A and B. The other pair has one orientation when the sum is nonzero and two when it vanishes. Each case occurs for two choices of A and B. Subtracting the two copies of H and adding the balance equation gives an equation with every coefficient odd, so every integer point has even sum too.

## Check it

Run `python3 -B validation/ring-chronology/check_three_sign_tables.py` at the root of the checkout or extracted package. For each table the program checks membership of every sign vector by rational row reduction. It also tests the odd-coefficient equations and checks an odd integer witness for each star. The stored masks include both orientations. The code explains the bit order.

The [branch study](../research-notes/port-note.pdf) treats arbitrarily many sites. In that setting, an odd integer point need not be a signing. The three-site classification above is a written argument and an exhaustive calculation. It makes no claim of chemical realizability or historical priority.
