# How many carbons are needed to host the old sites?

Count an old site only if its four ligands are constitutionally distinguishable in the open alkane. Use ordinary carbon and hydrogen, with no isotope labels. For positive even *k* the smallest alkane hosting *k* such sites has **2*k* + 4 carbons**. For positive odd *k* the minimum is **2*k* + 5**. The examples below have exactly *k* sites. The lower bounds apply even if one asks only for at least *k*.

## Counting the vertices

In the carbon tree write *d*, *t* and *q* for the numbers of vertices of degrees two, three and four. The sum of the degrees is twice the number of edges. Hence the number of leaves is *t* + 2*q* + 2 and the carbon count is

*n* = 2*t* + 3*q* + *d* + 2.

Every designated site has degree three or four. Put *u* = *t* + *q* − *k*, the number of branch vertices outside the designated set. Then *n* − (2*k* + 2) = 2*u* + *q* + *d*.

Suppose *k* ≥ 2. Join the branch vertices into a tree by retaining the paths between them and suppressing intermediate degree-two vertices. Each end of this tree has at least two pendant arms extending away from the other branch vertices. They are unbranched carbon chains. A designated end needs two unequal arms, so at least one degree-two vertex lies in its pendant arms. Different ends require different vertices. An undesignated end instead contributes two units through *u*. There are at least two ends, so the overhead 2*u* + *q* + *d* is at least two.

Equality requires exactly two ends, all branch vertices designated and trivalent, and precisely one pendant degree-two vertex at each end. Thus the branch vertices form a path of adjacent carbons. Its two ends each carry methyl and ethyl, and every internal vertex carries methyl. There is no other equality skeleton.

At an internal site the path arms both outrank methyl. They agree until the nearer end runs out of trivalent continuation. More explicitly, on proceeding one step past that end, the best continuing carbon is an ethyl methylene with forward row [C,H,H], whereas on the longer side a path carbon supplies [C,C,H]. The longer side wins. For even *k* every internal site has unequal distances to the ends. The end sites also have distinct ligands since the adjacent path carbon outranks ethyl, which outranks methyl. For odd *k* ≥ 3, reflection exchanges the middle site's path arms and prevents equality. Adding one carbon to one terminal ethyl gives propyl and breaks this last tie. At the middle site the two ends are reached simultaneously, and the propyl continuation eventually outranks ethyl. At every off-middle site the earlier methylene-versus-trivalent comparison is unchanged.

For *k* = 1, a trivalent site requires three distinct rooted carbon arms. Only one rooted arm has size one and only one has size two, so their total size is at least six. At a quaternary site even three of the four distinct arms require six carbons. Methyl, ethyl and propyl on a single CH realize the seven-carbon minimum.

## Why the minimum even skeleton cannot always reverse every site

Assume closure adds one bond between previously nonadjacent carbon atoms, preserves the four immediate neighbours and the local tetrahedral hand of every old site, and requires each post-closure ranking to be strict under Sequence Rule 1a. In particular no old site is a closure endpoint. For even *k* ≥ 4, the unique minimum skeleton above cannot reverse all *k* letters under these conditions.

Number the path sites 1 through *k*. At site 2 the inward arm through site 3 originally outranks the outward arm through site 1. H remains last. Even if closure touches the pendant methyl of site 2, its carbon then has at most one forward carbon, while each path neighbour has two. Thus reversal at site 2 requires the outward arm to overtake the inward arm.

Compare the two carbon children of site 1 with the two carbon children of site 3, always excluding the edge back toward site 2. On the inward side, site 4 is a child with forward row [C,C,H]. This applies also at *k* = 4, where those two carbons are the methyl and ethyl of the far end. On the outward side the methyl child can acquire at most one forward carbon. The ethyl methylene also has only one forward carbon unless it is a closure endpoint. If it is untouched, both outward child rows are at most [C,H,H], so the inward arm wins by the third sphere. This comparison survives short ring closures. The inward walk 2–3–4 has three distinct original sites, and neither forward neighbour of 4 is an earlier site on that walk. On the outward side a ring duplicate still counts as carbon at its occurrence and cannot supply a second forward carbon to an untouched methylene or to a methyl touched only once.

Consequently reversal at site 2 requires closure at the near ethyl methylene. Reversal at site *k* − 1 requires closure at the other ethyl methylene by the same argument. Joining those two atoms gives a ring of *k* + 2 carbons with one methyl on every ring carbon. Reflection about any old site exchanges its two ring directions, so Rule 1a ties them. This rules out the proposed closure. The proof does not exclude assignments made using later stereochemical rules.

The two-site exception is real. Its eight-carbon minimum has no internal site, and joining the two end methyl groups reverses both letters by interchanging the methyl-derived arm and ethyl at each old site. See the [named C8 witness](README.md#check-it-on-two-named-compounds). The hosting minima alone do not determine the sharp all-reversal counts at larger *k*.
