# One lowercase descriptor detects achirality on a ring with an odd number of active carbons

Take the [saturated C/O/S monocycle domain](heterocycle-ring-recovery.md) with ordinary isotopes, divalent ring O/S and the admitted nonstereogenic pendant trees. Count a ring carbon as **active** when its two pendant trees are constitutionally distinct. Specify its local tetrahedral hand even if the final CIP descriptor is absent. Let $A$ be the number of active sites, which can differ from the physical ring size. Achirality here means that the specified configuration and its mirror are related by a constitutional graph isomorphism. This does not address the point group or chirality of an individual conformation.

**Theorem.** If $A$ is odd and at least three, a configuration is achiral if and only if its complete indexed CIP array contains a lowercase r or s. For an achiral configuration the number of lowercase sites equals the order of its subgroup of constitution-preserving, hand-preserving rotations. If the constitution admits a reflection, there are exactly $2^{(A-1)/2}$ achiral molecular configurations on this constitution. If there is no reflection, there are none.

## A lowercase site gives a particular symmetry

Number the active sites around the cycle. At each site order the two pendant trees by their distinct constitutional keys, and use the frame (previous ring atom, next ring atom, first pendant, second pendant). A hand given in the opposite pendant order must be complemented during this conversion. Ring rotations then permute the bits unchanged. Ring reversals permute and complement the bits because they exchange the two ring slots. Physical mirror inversion complements all bits with locants held fixed. Extra automorphisms inside pendant trees do not change an active hand. Preserving the constitution includes preserving all spacer atoms and pendant trees, even when working on the smaller polygon of active sites.

An active focus can receive a lowercase letter only when its two ring arms tie constitutionally. This is exactly the existence of the constitutional reflection through that focus. With odd $A$, each constitutional reflection fixes exactly one active carbon: it acts on the active polygon by $j\mapsto a-j$, and $2j=a\pmod A$ has exactly one solution. Conversely a physical focus determines at most one reflection. All the other active carbons occur in exchanged pairs; since $A\ge3$, there is at least one donor pair.

Fix such a reflection $s$ and its fixed active focus. At a matched donor pair $j,sj$, reflection transports the occurrence-specific priorities while swapping the two cyclic slots. The XOR of the two uppercase auxiliary bits is consequently $1+h_j+h_{sj}$ modulo two. This comparison holds even if the order on the unrolled digraph differs from the primary order on the physical atoms. The two arms give the same like/unlike result at a later donor exactly when its XOR agrees with the reference pair's XOR. A lowercase letter requires every like/unlike comparison to tie and requires the two references to be opposite. Equivalently, **every** paired auxiliary XOR is one. The arms encounter every other active site, so this is precisely

$$h_j=h_{sj}\qquad\text{at every active site }j.$$

The fixed focus itself imposes no equation. Thus the lowercase sites correspond one-to-one to the constitutional reflections preserving the plain hand pattern under permutation alone. Such a reflection takes the physical mirror to the original configured molecule: its frame complement cancels the mirror complement.

Conversely, if the configuration is achiral, some constitutional symmetry takes the mirror to the original. A rotation would have to permute the hand pattern to its bitwise complement. This is impossible for odd $A$, since a permutation preserves the number of ones, while complementation changes it. Hence the symmetry is a reflection of the kind characterized above and its fixed active carbon is lowercase. Uppercase sites can coexist with lowercase sites in an achiral molecule. The test requires an odd number of active sites and the stated pendant restrictions.

## What the number of lowercase sites measures

Let $K$ be the subgroup of constitutional rotations preserving the hand pattern. If one constitutional reflection $s$ preserves the plain hand pattern, all such reflections are exactly $Ks$. Indeed the product of any two is a rotation in $K$, and composing any rotation in $K$ with $s$ produces another such reflection. With one fixed active site per reflection and one possible reflection per fixed focus, the number of lowercase sites is $|K|$.

On the cyclically ordered active polygon the least positive shift preserving the **whole decorated configuration** is therefore $A/|K|$ active-site steps, taking $A$ for the identity-only subgroup. This period records both constitutional data and the hands. It is not in general the raw bit word's period. A primitive three-site constitutional pattern F, Cl, Cl with identical frame bits, for example, has just one permissible reflection and one lowercase carbon, even though the bits alone repeat after one step.

## Counting achiral molecules

Let $G$ be the group of constitutional motions of the ring, with the nontrivial frame action just described, and $J$ physical mirror inversion. Ring motions commute with $J$. The achiral molecular count is

$$\frac{1}{|G|}\sum_{g\in G}|\operatorname{Fix}(gJ)|.$$

To see this, sum pairs $(h,g)$ with $gJh=h$ by molecular orbits. A chiral orbit contributes nothing. For each hand word in an achiral orbit, the suitable $g$ form a coset of its stabilizer. The number of words in the orbit times that stabilizer size equals $|G|$, giving exactly one after division. The cyclic action on active sites is faithful for $A\ge3$, since fixing three physical cycle vertices forces the identity.

At odd $A$ the rotations contribute zero by the population argument. For each reflection the two complements in $gJ$ cancel, leaving one freely chosen bit on the fixed active vertex and one per exchanged pair. Each reflection therefore contributes $2^{(A+1)/2}$. When a reflection exists, the reflections form a coset of the rotations and constitute exactly half of $G$. This proves the stated count, independently of the number of constitutional rotations. Without a reflection the sum is zero.

The same fixed-word formula gives a count for **even** $A\ge4$, without asserting the lowercase test. A constitutional rotation by $k$ active steps has $c=\gcd(A,k)$ cycles of length $A/c$. Its contribution to the numerator is $2^c$ if that length is even, and zero otherwise, since bits must alternate around each cycle. For a constitutional reflection fixing $f$ active vertices the contribution is $2^{(A+f)/2}$. Sum these contributions and divide by $|G|$. At even $A$ an achiral state can arise from a rotation taking the mirror back, or from a reflection fixing no active vertex; the odd-size argument does not detect these through a lowercase site.

For counts restricted to a particular indexed array, use the [affine inverse and target stabilizer](ring-affine-inverse.md#from-indexed-words-to-distinct-molecules). The whole-constitution count here includes every attainable descriptor array.

## Distribution by the number of lowercase sites

Assume now that $A$ is odd and the constitution admits reflections. Let $t$ be the number of constitutional rotations, including the identity, so $t$ divides $A$. For each positive divisor $d$ of $t$, the number of achiral molecular configurations whose lowercase count is **divisible by** $d$ is

$$B_d=2^{(A/d-1)/2}.$$

Indeed, divisibility is equivalent to invariance of the hand pattern under the unique order-$d$ subgroup of the cyclic rotation group. These restricted hand words are constant on its site orbits, and thus have $A/d$ independent bits. The restricted set is invariant under every constitutional symmetry and physical mirror inversion, so counting inside it neither splits nor merges any molecular classes. Apply the same fixed-word average using the original group. No rotation composed with mirror inversion can fix a restricted word since the quotient has an odd number of bits. Every reflection acts on the cyclically ordered $A/d$ positions by $j\mapsto a-j$, with one fixed position and the others paired. Its composition with the physical mirror contributes $2^{(A/d+1)/2}$ fixed restricted words. Again half the group elements are reflections. This argument includes the single-position quotient $A/d=1$, where both constant hands form one molecular class.

Write $E_d$ for the number of achiral classes with **exactly** $d$ lowercase sites. Since $B_d$ is the sum of $E_e$ over the multiples $e$ of $d$ dividing $t$, compute $E_d$ in decreasing divisor order by subtracting all strict multiples. Equivalently, with $\mu$ the number-theoretic Möbius function,

$$E_d=\sum_{d\mid e\mid t}\mu(e/d)\,2^{(A/e-1)/2}.$$

No other positive lowercase counts occur. On a uniform ring with nine active carbons, the divisibility counts for $d=1,3,9$ are 16, 2 and 1. Thus 14 achiral molecules have one lowercase descriptor, one has three, and one has nine.

A. T. Balaban applied Pólya enumeration to stereoisomers, enantiomers and constitutional isomers of substituted cycloalkanes in [*Chemical Graphs. XXXII. Constitutional and Steric Isomers of Substituted Cycloalkanes*, Croatica Chemica Acta 51 (1978), 35–42](https://hrcak.srce.hr/en/file/288908). This supplies historical context for counting molecular orbits. The extra ingredient used here is the donor comparison that identifies the rotation stabilizer order with the number of lowercase CIP sites on each achiral configuration.
