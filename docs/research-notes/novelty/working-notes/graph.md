# Exact minimum for the graph of pair tests

**Written proof proposed during the novelty review.** This concerns one restricted construction in [the six-row study, Proposition 4](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/paired-note.pdf#page=24). The graph problem makes sense for every even k. Only powers of two are used for the original binary readout. No claim is made about arbitrary sign-system width, priority, or formal verification.

## Statement

On k vertices take a connected loopless multigraph. Its degrees must all have the same parity and its number E of edges must be odd. Require the only real vectors satisfying

    Σᵢ aᵢ = 1,      aᵢ + aⱼ ∈ {0, 1} for each edge ij

to be standard basis vectors, with one entry equal to one and all other entries zero. Parallel edges count separately. The minimum E is 15 for k = 6 and 8, 17 for k = 10, and the least odd integer at least 4k/3 for every even k ≥ 12. No such graph exists for k = 2 or 4. This conclusion requires the edges and the normalization to suffice on their own. Extra columns may contribute further tests in less restricted models.

## Background and scope

[Filmus and Ihringer, Theorem 1.2](https://arxiv.org/pdf/1801.06034#page=2) give the complete-graph case for k ≥ 6 via Boolean degree-one functions on the full Johnson slice. [Bougard and Joret, Proposition 5, p. 4](https://gjoret.be/papers/turan.pdf#page=4) characterize the minimum edge count of a connected simple graph with fixed stability number. This includes the extremal input for k = 8 below. For even k ≥ 12 and stability number k/2 − 2 their formula alone gives k + 3 edges, by taking four triangles and k/2 − 6 disjoint pairs before connecting the pieces. The pair-sum tests impose further constraints involving neighborhoods and degrees. In particular there is no assumption that removing any edge increases the stability number.

## Necessary conditions

Let α be the independence number of the underlying simple graph. An independent set of size k/2 − 1 gives a forbidden vector with −1/2 there and +1/2 elsewhere. The total is one and all edge sums are zero or one. Thus α ≤ k/2 − 2, already excluding k = 2 and 4. At k = 6 this requires a complete graph with at least 15 edges.

For k ≥ 8 two further tests follow from a vector equal to −1 at a vertex v and +1 at two other vertices, with zeros elsewhere.

- If v has only one distinct neighbor u, then u is universal. Otherwise choose u and one of its nonneighbors as the two positive entries.
- If v has exactly two distinct neighbors, they must be adjacent. Otherwise put the positive entries at those two neighbors.

## Lower bound for even k ≥ 8

Count degrees with multiplicity. In the odd-degree case with no leaves, 2E ≥ 3k. If there are l degree-one vertices, they form an independent set and l ≤ k/2 − 2. A universal neighbor of one leaf has degree at least k − 1. Thus

    2E ≥ k − 1 + l + 3(k − l − 1) ≥ 3k.

Suppose the degrees are even. Let h be the number of vertices of degree at least four, called high vertices. All others have degree two. Counting degrees gives E ≥ k + h. If a low vertex has a single distinct neighbor, universality gives 2E ≥ 3(k − 1). This implies E ≥ 4k/3 for k ≥ 10 and E ≥ 11 when k = 8.

Otherwise, any two adjacent low vertices share a third neighbor, which is high by connectedness and k > 3. All other low vertices have two adjacent high neighbors. Write b for the number of low pairs and z for the number of single low vertices. The graph induced on high vertices is connected, since the neighbors of each single low vertex give a shortcut. There is at least one high vertex. With e edges among high vertices,

    k = h + 2b + z,     E = 3b + 2z + e.

We have e ≥ h − z/2. For z ≥ 2 this is immediate from connectedness. For z = 0 we have h even and positive. The connected high graph has all degrees even and thus at least h edges. For z = 1 we have h odd and at least three. Precisely the two neighbors of the single low vertex have odd degree in the high graph, and they are adjacent. A tree with only two odd-degree vertices must be a path, since all its leaves have odd degree. Its ends cannot be adjacent for h ≥ 3. Thus e ≥ h in this case too.

Substitution gives E ≥ (3k − h)/2. Twice this bound plus E ≥ k + h gives 3E ≥ 4k.

## The exceptions at eight and ten

**Eight vertices.** Here α ≤ 2. If α = 1 the underlying simple graph is complete. Otherwise [Bougard and Joret, Proposition 5](https://gjoret.be/papers/turan.pdf#page=4) gives at least 13 distinct edges. Equality requires two four-vertex cliques joined by an edge. Their twisted alternative only applies when 2α < k < 3α. If E = 13, no parallel edge is available and the bridge gives two degree-four vertices and six degree-three vertices. This violates uniform degree parity. The next odd possibility is 15.

An independent argument uses α ≤ 2, uniform degree parity and the neighbourhood test above. Suppose E ≤ 13. A vertex with at most one distinct neighbor would force at least six nonneighbors forming a clique. With exactly two neighbors it forces a triangle on itself and its neighbors and a clique on the remaining five. These require all 13 edges before connecting them. Thus every vertex has at least three distinct neighbors. All degrees must be odd under the edge budget, and at least seven vertices have degree three. The four nonneighbors of one such vertex form a clique. Any degree-three member of that clique has no outside neighbor, so the four outside vertices also form a clique. The two cliques use twelve edges. One more edge cannot connect them and keep all degrees odd.

**Ten vertices.** Here α ≤ 3. Suppose E ≤ 15. In the odd case with leaves the preceding bound allows only l = 3. The three leaves have the same universal neighbor, and any other vertex outside these four would extend them to an independent set of four. Without leaves every degree equals three. By [Brooks's theorem as stated in Bougard and Joret, Proposition 2](https://gjoret.be/papers/turan.pdf#page=2), the underlying connected simple graph has a coloring with at most three colors. It has maximum degree at most three, is too large to be complete and has even order. A color class of size four contradicts α ≤ 3.

In the even case h ≤ 5. If a low vertex has only one neighbor, the universal neighbor has degree at least ten, leaving room for at most one other high vertex because 2E ≤ 30. Every low vertex has a high neighbor, so the graph on at least eight low vertices has maximum degree one and contains an independent set of four. Otherwise the b pairs and z singles supply an independent set of b + z = (10 − h + z)/2. For h ≤ 5 this is at least four except when (h,z) is (4,0) or (5,1). In those cases at most b + 2z high vertices meet any low vertex, respectively three or four. An untouched high vertex extends the three chosen low vertices to four. Thus E ≥ 17.

## Matching constructions

Any connected graph here built from triangles covering all vertices forces all coefficients integral or all strictly half-integral. A triangle makes twice each coefficient integral, and adjacency propagates the fractional part. In the integral case a negative entry would force two adjacent neighbors to be at least one, a contradiction. Nonnegative integers totaling one give precisely the standard basis vectors.

In the half-integral case the sum on a triangle is at least 1/2 since twice that sum is a positive odd integer. On a clique of size r ≥ 3 the sum is at least (r − 2)/2. Indeed at most one entry can be negative, and its magnitude would be a lower bound on every other entry.

- At six, take the complete graph. At eight take two disjoint four-vertex cliques and add a triangle meeting both, allowing one repeated edge. Both constructions have 15 edges with odd degrees. Their half-integral sums are at least two.
- At ten take a four-vertex clique on 1, 2, 3, 4 and two disjoint triangles with chosen vertices x and y, one in each. Add edges 1x, 2x, 3x, xy, 4y. All degrees are even, there are 17 edges, and the three cliques give half-integral sum at least two.
- For even k ≥ 12 take q = 2⌊k/6⌋ ≥ 4 hubs. Distribute (k − q)/2 pairs of new vertices among the hubs, at least one pair each. Join each pair and its hub in a triangle. Join the hubs by a cycle. If E₀ = (3k − q)/2 is even, insert an existing nonhub vertex immediately after its own hub on that cycle, allowing a repeated edge. All degrees are even. Since 0 ≤ k/3 − q < 2, E₀ = ⌈4k/3⌉, and the optional insertion makes the count the least odd integer above or equal to 4k/3. Within each group choose a triangle through the hub. The other vertices of the group form disjoint pairs of nonnegative sum. Thus a half-integral vector has total at least q/2 ≥ 2, impossible.

For powers of two k ≥ 16, insertion is equivalent to 4 dividing q. The separate pin and p + 1 pairs in the binary readout add 2p + 3 arms. At eight this gives 24, and at 64 it gives 102. The lower bound addresses the graph tests only.

## Arithmetic checks

For each even k from 6 through 1,000, we constructed one graph as above, distributing the pairs cyclically among the hubs. The edge count, vertex count and degree parities matched the formulas. For even k from 6 through 18 we also enumerated both coefficient alphabets after doubling. A triangle gives 2aᵢ as the sum of two edge bits minus a third, hence it belongs to {−1, 0, 1, 2}. Connectivity leaves the alphabets {0, 2} and {−1, 1}. Each construction had exactly k normalized integral solutions and no half-integral solution. These checks verify examples, with optimality supplied by the argument above.
