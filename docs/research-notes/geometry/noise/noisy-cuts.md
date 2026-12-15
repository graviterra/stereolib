# How much must two observers remember about one ring?

[Geometry studies](../) · [Download the ZIP](../../packages/universal-noise.zip) · [Study](README.md) · [Replay guide](replay.md) · [Proof entry point](../../../../TetraStereo/Combinatorics/UniversalNoiseResults.lean)

TetraStereo research note · 15 December 2026

[Six-ring reconstruction and measurement error](README.md) · [Lean results](../../../../TetraStereo/Combinatorics/UniversalNoiseResults.lean)

Two observers each record the same orientation sign three times. They allow one mistaken reading across all six observations. The first observer sees either $+++$ or $++-$. Both give a positive majority. If the second sees $++-$, only the first history permits a common positive sign within budget. The first observer must communicate **which sign and how many errors it already costs**. Exactly four messages suffice.

## Where the sign comes from

Take a labelled six-cycle with equal bond lengths and equal bond angles. In units of the bond length write $q>1$ for the common squared distance two bonds apart. Both observers know the same exact, positive, nonconstant triple of squared distances across the ring, in order $03,14,25$. These readings [determine the scale and $q$ uniquely](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseUnique.lean).

Choose a longest opposite chord, resolving ties identically. Take the four consecutive sites $A,B,C,D$ starting at its lower index. Write $d$ for its squared length in bond units and $V=\det(B-A,C-A,D-A)$ in the same normalization. The [orientation proof](../../../../TetraStereo/Combinatorics/UniversalNoiseInverseHand.lean) gives
\[
4V^2=(d-(q-1)^2)(1+2q-d).
\]
Every opposite squared length lies in $[(q-1)^2,1+2q)$. Nonconstancy makes the maximum strictly greater than the lower endpoint. Thus $V$ cannot vanish. Inversion through the origin preserves the readings and reverses the sign. Equal signs identify poses related by a proper rigid motion.

Each observer now reports repeated signs of this **one ordered quartet**. The [ring theorem](../../../../TetraStereo/Combinatorics/UniversalNoiseRingCut.lean) allows $t$ arbitrary sign errors in total. With more than $2t$ readings on each side, exactly $2(t+1)$ live messages are necessary and sufficient. This assumes fixed labels, exact chord data and a single pose. It makes no claim about experimental sign access, conformational stability or chemical distinctness under atom exchange.

## From code states to a shared error budget

[OpenAI’s *Arithmetic tensor geometry*, Appendix A](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7367-L7383) suggested examining the matrix of compatible reports across a cut. For a finite abelian group code $C$ split into $L,R$, its rank over every field is $|\pi_L C|\,|\pi_R C|/|C|$. Distinct nonempty rows have disjoint supports, corresponding to the quotient states of [Forney and Trott, Theorems 5.1–5.2](https://arxiv.org/pdf/cs/0408038#page=12). We ask what survives when individual signs can flip. The preprint treats Euclidean and divisibility errors in tensor approximation.

Suppose the clean relation on binary words consists of $h\ge2$ nonempty products $A_s\times B_s$. On each side require Hamming distance greater than $2t$ between distinct blocks. Accept $(x,y)$ when some $s$ satisfies
\[
d_H(x,A_s)+d_H(y,B_s)\le t.
\]
The triangle inequality leaves at most one eligible block per side. Every [distance layer](../../../../TetraStereo/Combinatorics/UniversalNoiseLayers.lean) from zero through $t$ occurs. Walk by single flips from one block to another. Distance from the starting block changes by at most one per step.

A live left word has at least one accepted continuation. At distance $i$ from $A_s$ its continuations are exactly the words within $t-i$ of $B_s$. This gives $h(t+1)$ messages and as many rectangles covering the accepted pairs, one product per message. If any left words have no continuation, together they require one extra message for a total decision.

In the ring experiment each side has two clean words, all positive and all negative. Their distance is the number of readings on that side. With $2t+1$ left readings every left word is live. With $2t+2$, an even split between signs is already dead.

Choose left representatives at distances $i$ and right representatives at distances $t-j$ for $0\le i,j\le t$ in each block. The resulting submatrix has diagonal blocks $[i\le j]$ and zeros elsewhere. Its determinant is one, proving [rank $h(t+1)$ over every field](../../../../TetraStereo/Combinatorics/UniversalNoiseBlockRank.lean) for finite inputs. The upper bound follows by counting distinct nonzero rows. No all-yes rectangle can cover two diagonal entries since one crossed entry would be zero. Thus the [live message and rectangle counts](../../../../TetraStereo/Combinatorics/UniversalNoiseBlocks.lean) are both optimal.

## When the rows overlap

Suppose both sides map onto a finite abelian group $G$ and acceptance means $y-x\in D$ for their images, with $D$ nonempty. Two rows agree exactly when their difference [preserves $D$ by translation](../../../../TetraStereo/Combinatorics/UniversalNoiseHamming.lean). Thus the message count is $|G|/|\{g:D+g=D\}|$.

For $b$ unrestricted binary signs per side, allow $t$ disagreements. All $2^b$ messages remain necessary for $t<b$. Given distinct words, flip up to $t$ agreeing positions in the first, using as many as possible. The result is within budget of the first and outside the second. For $t\ge b$ one message suffices.

At radius one, each [Walsh character](../../../../TetraStereo/Combinatorics/UniversalNoiseWalsh.lean) of weight $k$ has eigenvalue $1+b-2k$, from the unchanged word and the $b$ single flips. Real rank is $2^b$ for even $b$ and $2^b-\binom{b}{(b+1)/2}$ for odd $b$. Three unrestricted signs therefore require **eight messages at rank five**. The repeated ring experiment has just one underlying sign, which is why the separated-block calculation applies there.
