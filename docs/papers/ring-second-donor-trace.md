# One comparison bit per active carbon bounds the inverse by sixteen

Consider the [ordinary-isotope saturated C/O/S monocycle reader](heterocycle-ring-recovery.md) with nonstereogenic pendant trees. Use fully specified tetrahedral hands on its $A\ge5$ active carbons. Suppose **each active carbon is fixed by a constitutional reflection**. This hypothesis refers to the constitution, not the configured molecule. Label the active sites $i$ modulo $A$ in cyclic order. At each one use the oriented frame (previous ring atom, next ring atom, higher pendant, lower pendant), ordering the distinct pendants by their constitutional keys. Convert hand bits to this order before using the formulas.

For each focus, record one bit $t_i$. It is one when Rule 4b first decides at the **second active donor depth** and zero otherwise. Count donor depths in active-site steps. An intervening CH₂, O or S site supplies no donor; two active steps need not be two physical bonds. A zero does not distinguish a later Rule 4b decision, a Rule 5 decision, and an absent descriptor.

**Theorem.** Every attainable complete indexed trace $t$ has exactly

$$2^k\quad\text{indexed hand words},\qquad
k=1+\mathbf 1_{2\mid A}+2\mathbf 1_{3\mid A}.$$

Thus at most sixteen hand words survive, regardless of the physical ring size, pendant trees or number of spacers. These counts precede comparison with final CIP letters and quotienting by molecular symmetries. If $A$ is odd and not divisible by three, the trace **and** complete indexed CIP array together determine one molecular configuration whenever they are attainable.

## Deriving the trace directly from the donor arms

At focus $i$, reflection exchanges the two arms and hence the donors $i+d$ and $i-d$ at the same physical depth. The occurrence-specific constitutional rankings are transported while the two cyclic slots of the canonical hand frame exchange. Therefore the XOR of the two auxiliary R bits at active depth $d$ is

$$X_d=1+h_{i+d}+h_{i-d}$$

over $\mathbb F_2$. Individual auxiliary letters can depend on the pendant ranks and on proximity to a ring closure; the paired XOR does not. At depth one each arm sets its reference letter. Depth two is the first possible later comparison. Exactly one arm matches its own reference there if and only if $X_2\ne X_1$. Consequently

$$t_i=h_{i-2}+h_{i-1}+h_{i+1}+h_{i+2}.$$

This derivation uses no calibration on fluorine, any other substituent, or any earlier molecular example. At $A=5$ the four donor indices are distinct and exhaust the other sites, so $t_i=h_i+\sum_j h_j$. For even $A\ge6$, the antipodal active vertex first occurs at $A/2\ge3$ active steps and cannot affect this bit. We do not extrapolate the four-distinct-donor interpretation to smaller cycles.

## The cyclic linear system

Let $E$ be the cyclic forward shift on the $A$ hand coordinates. Apart from the invertible factor $E^{-2}$ the trace operator is

$$P(E)=1+E+E^3+E^4=(E+1)(E^3+1).$$

Identify cyclic words with $\mathbb F_2[x]/(x^A+1)$ using the corresponding shift. Write $g=\gcd(P,x^A+1)$. The kernel of multiplication by $P$ consists of the multiples of $(x^A+1)/g$ in this quotient. Indeed, after cancelling $g$, the remaining factors of $P$ and the modulus are coprime. Thus the dimension of the kernel is $\deg g$, and every nonempty fibre is a translate of that kernel.

Now $P=(x+1)^2(x^2+x+1)$. The factor $x+1$ occurs in $x^A+1$ once for odd $A$ and at least twice for even $A$. The irreducible quadratic has roots of multiplicative order three, and contributes its two degrees exactly when $3\mid A$. This proves the dimension formula. In particular there are exactly $2^{A-k}$ attainable trace words out of $2^A$ binary observations.

| Active size | Indexed hands per attainable trace |
|---|---:|
| Odd, not divisible by three | 2 |
| Even, not divisible by three | 4 |
| Odd, divisible by three | 8 |
| Divisible by six | 16 |

**Reconstruction.** Solve the displayed binary equations by elimination. Inconsistency rejects a proposed trace. A particular solution and a basis of at most four kernel elements give all candidates; evaluate the native forward CIP reader on those candidates if final letters are also known. Alternatively, $k$ consecutive known hands suffice to distinguish the candidates. For two solutions their difference $u$ satisfies both $P(E)u=0$ and $(E^A+1)u=0$. Bézout's identity gives $g(E)u=0$, a recurrence of order $k$ with nonzero leading and constant coefficients. If any $k$ consecutive difference bits vanish, the entire cyclic word vanishes. Fewer than $k$ binary hand observations cannot distinguish all $2^k$ candidates of an attainable trace without additional information.

## Why two indexed candidates still give a unique molecular inverse at odd size coprime to three

Here $k=1$, so the two candidates are a word and its bitwise complement, which represents the physical mirror at fixed locants. At an uppercase site physical inversion interchanges R and S: it complements all auxiliaries while preserving every like/unlike comparison, then complements the focus hand. Hence even one uppercase letter chooses one indexed candidate.

If there is no uppercase letter, there must be a lowercase one. To see why the whole array cannot be absent, consider a single absent focus. At least one donor pair exists. All like/unlike comparisons tie and the two references agree, so every auxiliary pair has XOR zero. Every off-axis hand pair is therefore opposite. The focus is the only fixed active vertex of this reflection because $A$ is odd. Writing $w$ for the number of one bits in the entire hand word, we obtain $w=(A-1)/2+h_i$. If every focus were absent, this equation would force every $h_i$ to have the same value, contradicting the opposite pairs at any focus. Finally, a lowercase site on an odd-active ring certifies achirality by the [reflection criterion](odd-ring-chirality.md). The complementary candidates then represent the same molecule. The result promises one molecular class, not necessarily a unique indexed hand word.

The trace is additional information about the forward comparison. An R/S/r/s array need not report the depth at which Rule 4b decided, so these bounds do not apply to the ordinary array alone. A software implementation can expose the bit when it ranks specified structures. This note asserts no spectroscopic measurement of the trace, experimental preparation of any configuration, or recovery from an unaugmented systematic name.
