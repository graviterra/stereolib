# One ring closure can reverse k descriptors using at most 2k + 7 carbons

For every positive integer *k*, an ordinary acyclic alkane with at most 2*k* + 7 carbons has exactly *k* constitutionally stereogenic carbons whose descriptors all reverse on adding one C–C bond. Every old centre retains its four neighbours and their local spatial order. The construction uses 2*k* + 6 carbons for even *k* and 2*k* + 7 for odd *k* ≥ 3. The [seven-carbon example](README.md) supplies *k* = 1. These are upper bounds.

## How to build the odd family

Start with an even number *m* = *k* − 1 of consecutive CH(Me) units. Put a CH₂ at each end, called L and R. Give R an ethyl substituent. Attach L to a carbon P bearing H, methyl and isopropyl. Close the ring by joining L to R, removing one implicit H from each. For *k* = 3 the open carbon skeleton can be written as (Me)₂CH–CH(Me)–CH₂–CH(Me)–CH(Me)–CH₂–CH₂–Me. Join the two CH₂ atoms immediately flanking the central CH(Me) pair.

The *m* internal units contribute 2*m* carbons, L and R contribute two, ethyl contributes two, and the branch rooted at P contributes five. This gives 2*m* + 9 = 2*k* + 7. The isopropyl CH has two identical methyl groups. Thus only the *m* internal sites and P can be stereogenic in the open alkane.

## The first unequal sphere at each internal site

The ring has even length *m* + 2. For any internal focus the distances along the open spine to its two ends differ, so call the smaller distance *d*. Each spine arm outranks the focus's methyl and H before and after closure. Compare those two arms against a uniform CH(Me) backbone.

In the open molecule the two arms tie until sphere *d* + 1. The nearer end's forward children are [C,H,H], whereas the opposite arm still encounters an ordinary internal CH with [C,C,H]. The arm toward the farther end wins.

After closure every backbone site is CH. Through sphere *d* + 1 both arms therefore agree. At the nearer end there are now two carbon children, one on the continuing backbone and the other on its pendant branch. The backbone child gives [C,C,H]. Its pendant sibling gives [C,H,H] for ethyl or [C,C,H] for P. On the opposite arm the corresponding children give [C,C,H] and [H,H,H]. The first pair outranks the second under the Rule 1a ordering of sibling groups, even when the two near groups tie each other. All contributions from methyl branches encountered earlier match. The nearer end wins at sphere *d* + 2.

If the end distances differ by just one, the two continuing backbone children in this comparison are the same real carbon reached from opposite sides. Each arm still sees [C,C,H] there. Their pendant siblings decide the result. The deciding sphere precedes a return to the focus, since *d* + 2 ≤ *m*/2 + 2 < *m* + 2 for *m* ≥ 2.

## The centre outside the ring

At P, methyl and H are third and fourth throughout. Before closure the isopropyl CH gives [C,C,H], ahead of L's [C,H,H]. After closure L also gives [C,C,H]. Its two carbon children lie on the ring and both give [C,C,H]. The two isopropyl methyls both give [H,H,H]. L now wins. The top two ligands have consequently exchanged at P and at all *m* internal sites. This proves strict constitutional stereogenicity in both graphs and reversal for any choice of old hands. The proof requires no configuration at the new ring centres.

For even *k* use *m* = *k* and put ethyl at both ends. The same internal calculation applies without P, giving the [even family](README.md) on 2*k* + 6 carbons. In the odd construction, replacing R's ethyl with methyl would make R an ordinary CH(Me) ring position. The ring would then have only one exceptional position, L. At the internal site antipodal to L, reflection interchanges the two ring arms while fixing that site and L. Its closed arms therefore tie constitutionally, so the proposed shortening fails.

## Replay

The [odd-family check](../../../validation/ring-chronology/check_dense_carbon_closure.py) constructs both molecular graphs, verifies their formulas and old stereocentre sets, preserves neighbour order and compares RDKit descriptors. It tests 18 odd counts through 127 and all 680 indexed hand assignments for *k* = 3, 5, 7 and 9. The independent constitution-only ring reader also checks the first unequal closed sphere at every internal site for odd *k* through 11. The [even-family replay](../../../validation/ring-chronology/check_carbon_ring_closure.py) covers its corresponding construction. These calculations concern molecular graphs with retained local hands and make no claim about a synthetic route.
