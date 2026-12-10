# Recovering ring hands from indexed CIP descriptors on a primitive constitution

**Theorem.** In the domain of the [branched monocycle reader](branched-cycloalkane-stereo.md), let each ring site's colour be its unordered pair of element-labelled rooted side trees. If no nonidentity cyclic rotation preserves the colour word, the complete indexed array of R, S, r, s and absent descriptors determines the configuration up to molecular graph symmetry. Indices specify which atoms correspond between the two arrays. The same conclusion holds for arrays compared under a constitutional isomorphism, by transporting one array through that isomorphism first.

The inputs are fully specified hands on ring carbons with distinct side trees, called active sites below. There is no independent hand at a site with equal sides. The ring is a single saturated carbon cycle with the elements and nonstereogenic pendant trees admitted by the reader. The result concerns local configurations, including their relative stereochemistry. It does not distinguish conformers.

## Finding the remaining unknowns

Fix a direction around the ring and order the two sides of each active site by constitutional key. A hand bit is measured in the frame (previous ring carbon, next ring carbon, first side, second side). Reversing the ring flips every transported hand bit in this convention. If sides were supplied in the opposite order at some sites, flip their bits when converting to this frame. Distinct sides can never be exchanged by a rooted constitutional automorphism at a fixed site.

By the [constitutional reflection criterion](unicyclic-constitutional-priority.md), the two ring directions tie at a site exactly when a colour-preserving reflection fixes it. Every active site with strict ring directions has four distinct constitutional priorities, so its uppercase descriptor recovers its hand directly. Two different reflections would compose to a nonidentity rotation. Thus a primitive word admits at most one reflection. If it exists, it fixes at most two ring sites, and two fixed sites are antipodal. Only active fixed sites of this reflection can remain to be recovered.

## Reading a reflection axis

Write σ for the reflection and fix an active site on its axis as focus. The two unrolled arms of the rooted CIP digraph contain corresponding occurrences of sites j and σj. Equal-side occurrences have no auxiliary and are skipped in both arms. At an active occurrence the ligand priorities are constitutionally strict. Reflection transports their order while exchanging previous and next in the cyclic frame. Thus the XOR of the two corresponding uppercase auxiliary bits is

$$
1 \mathbin{\oplus} h_j \mathbin{\oplus} h_{\sigma j}.
$$

This uses the occurrence-specific rankings, which can vary with distance and side trees. It does not require a pendant ligand to have the same rank at different distances. It also holds at an active antipode, where the XOR is always one.

If there is any off-axis active site, the first reference on each arm belongs to a mirrored pair of off-axis sites. Both reference letters are known from their already recovered hands and their constitutional occurrence priorities. Walking from the focus to the midpoint encounters a representative of **every** off-axis pair before encountering an antipodal site. The rest of the walk repeats these pairs in reverse order. A later position decides Rule 4b exactly when its auxiliary XOR differs from the reference XOR. Indeed that difference says that precisely one of the two current letters agrees with its arm's reference.

* If some off-axis hand pairs are equal and others opposite, a first change of XOR is encountered before the midpoint. All letters involved are known, so the winning direction is known. Inverting the focus descriptor recovers its hand. This works separately at either active fixed site.
* If every off-axis pair has equal hands, all auxiliary XORs are one, including at an active antipode. Rule 4b ties and Rule 5 selects the arm whose known reference is R. Again the focus hand is recovered directly.
* If every off-axis pair has opposite hands, their auxiliary XORs are zero. Without an active antipode the arms have identical lists and the descriptor is absent. Either focus hand is possible, and reflection exchanges them while preserving every recovered off-axis hand. With an active antipode, its two opposite auxiliary letters give the first Rule 4b decision. The two references agree, so changing the antipodal hand exchanges the winning arm. Changing the focus hand also exchanges its output letter. Thus the observed focus letter gives the XOR of the two axial hands up to a known constant. The two possibilities differ by a simultaneous flip at both fixed sites, exactly the action of reflection on these configurations.

An off-axis donor cannot occur alone on a reflection-symmetric constitution. Its reflected partner is also active. **One mirrored pair** is covered by the two uniform cases above.

## No off-axis donor

With no active fixed site there is only one configuration in this case. With one active fixed site its two arms have no auxiliaries, and reflection exchanges its two possible hands. With two active fixed sites the only auxiliary on each arm is an occurrence of the antipode. These opposite references give a Rule 5 decision. Flipping the antipodal hand reverses the winning arm and flipping the focus hand reverses the final letter. One lowercase descriptor therefore determines the relative parity of the two hands. Reflection realizes their remaining simultaneous flip. This includes rings whose two active sites bear different side pairs. The argument establishes the theorem in all cases.

**A weaker sufficient hypothesis.** Rotational primitivity is needed above only to locate the unknowns. The same proof gives recovery whenever there are no constitutionally tied active sites, or a single colour-preserving reflection fixes every constitutionally tied active site. In the latter case every off-axis active site is directly readable, which is the only information the axis calculation requires. This criterion is sufficient and makes no assertion of necessity. Periodic constitutions in general can have [inequivalent configurations with the same complete array](complete-ring-descriptor-collisions.md). The proof is in prose and uses the restricted reader's established forward rules.

## A converse for separated axes on halogenated rings

Consider a ring with H and one halogen X at every carbon. Call a site fixed by a constitutional reflection an **axial site**. If there are at least three axial sites, with spacing *q* ≥ 2 between successive ones, and at least eight carbons, there are two inequivalent configurations with identical complete indexed descriptors. This includes every even ring of size at least eight with exactly two vertex-fixing reflection axes. Its four axial sites divide the circumference into quarters.

The spacing is automatically uniform. If *p* is the least positive constitutional rotation measured in vertices (the circumference if there is no nontrivial rotation), all constitutional reflections have the form *i* ↦ *c* + *kp* − *i* modulo the circumference for a fixed *c*. Thus the axial vertices solve 2*i* ≡ *c* modulo *p*. Write *m* for their number, and number them from 0 through *m*−1 in positive cyclic order. On any open arc between successive axial sites we may specify primary letters arbitrarily. Each determines its nonaxial hand uniquely. At axial sites use the frame (previous, next, X, H), with 1 for clockwise.

**Local comparison.** Translation by 2*q* preserves the constitution, since it is a product of two consecutive axial reflections. At a nonaxial site a colour mismatch therefore occurs at some distance less than *q*. The comparisons recur with period 2*q*, agree at distance *q*, and those beyond *q* repeat earlier comparisons in reverse order. Through distance *q*+1 from an axial focus, the auxiliary at a nonaxial site is consequently its assigned primary letter. Indeed the nearer duplicate is at least *mq*−(*q*+1) bonds away, beyond the constitutional mismatch. At an axial occurrence the inward direction outranks the outward direction, which reaches its duplicate first. Thus at distance *q* the positive arm reads R precisely when the next axial hand is 1, and the negative arm reads R precisely when the preceding axial hand is 0. At the first distance where exactly one arm matches its own first letter, it wins by Rule 4b. A positive winner gives S for focus hand 1 and a negative winner gives S for focus hand 0. These are the [halocycloalkane occurrence rules](halocycloalkane-priority.md).

**Four or more axial sites.** Give every open arc only S letters, except the last arc, which receives only R letters. Compare axial hand words consisting of all zeros and of all ones except for a final zero. Both configurations give R at each axial site except the last, which reads S. The explicit comparisons below give the first decisive distance and the winning direction. Each reference pair is made of the two adjacent arc letters. The pair at *q* is given by the neighbouring hands as above, and the pair at *q*+1 is given by the next arcs beyond those neighbours.

| Focus index | All axial hands 0 | Only final axial hand 0 |
|---|---|---|
| 0 | q+1, positive | q, negative |
| 1 through m−3 | q, positive | q, negative |
| m−2 | q, positive | q+1, negative |
| m−1 | q+1, negative | q+1, negative |

Any symmetry permutes the axial sites. Rotations preserve their count of 1 bits and reflections complement it. Counts 0 and *m*−1 therefore separate the two configurations.

**Three axial sites.** Their circumference must be odd. On an even ring each vertex-fixing reflection fixes two antipodal sites, and each vertex belongs to just one such reflection. Thus *q* is odd, and *q* ≥ 3 here. Put *u* = (*q*−1)/2. On arcs 0 and 2, in positive cyclic order, assign *u* copies of R followed by *u* copies of S. On arc 1 reverse this order. Compare the axial hands 000 with 011.

At focus 0 the positive reference is R and the negative reference is S. At each off-axis pair exchanged by this reflection, primary descriptors are opposite. Since reflection exchanges the constitutional priorities of the cyclic directions, the corresponding physical hands are equal in our common frame. The other two axial hands are also equal to one another in both configurations. Thus every mirrored hand pair is equal. By the auxiliary XOR formula proved above, all paired auxiliaries are opposite, including those encountered late in the unrolled walk. All like/unlike comparisons tie and Rule 5 selects the positive arm, giving r in both cases.

At focus 1 the references are S and S. At focus 2 they are R and R. The two initial arc strings match in each case, so Rule 4b ties up to distance *q*−1. With axial hands 000, the auxiliary pair at distance *q* is S,R at both foci. The positive arm wins at focus 1 and the negative at focus 2. With 011, that pair is R,R at focus 1 and S,S at focus 2. Both comparisons tie. At distance *q*+1 the pair is R,S at each focus, so the negative arm wins at focus 1 and the positive at focus 2. Each focus changes both its winning arm and its hand, leaving its descriptor unchanged. The common axial array is **r, R, S**. The axial counts zero and two distinguish the configurations under every symmetry.

Together these constructions cover all *m* ≥ 3 and *q* ≥ 2 at circumference at least eight. This converse makes no claim for general branched pendants or equal-side sites.
