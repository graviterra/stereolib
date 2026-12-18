# When the spin returns, which symmetry comes back?

**Second edition · 18 December 2026 · Graviterra / TetraStereo**

[**Lean proof from lattice quotients to ground-state symmetry**](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/lattice-reconstruction.md) · [Arbitrary networks](../../TetraStereo/Combinatorics/UniversalSpinNetwork.lean) · [The eight-site ring](../../TetraStereo/Combinatorics/UniversalSpinRing.lean)

[20-page manuscript](spin-return-v2.pdf) · [Interactive rings](https://www.graviterra.org/spin-return) · [Reproduction ZIP](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/spin-return/2026-12-18-v2/reproduction.zip) · [First edition](spin-return.pdf)

[Spin precedents](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/loop-precedent.md) · [Mathematical precedents](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/math-precedent.md) · [Verification audit](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/verification-audit.md)

[Conditional cycle theorem](../../TetraStereo/Combinatorics/UniversalSpinResults.lean) · [Eight-site comparison](../../validation/check_spin_symmetry_return.py) · [Five-state points](../../validation/check_spin_symmetry_triple.py) · [Reconstruction by cycles](../../validation/check_spin_cycle_moments.py)

**The reconstruction theorem.** For any finite spin-½ exchange network, take the labelled quotient orders, the exchange couplings and a common finite group action preserving those couplings. These data determine the ground energy and the character of the entire ground space. For a proposed spin-square value, mixed moments test whether it occupies both endpoint ground spaces and is absent in the middle. Sections 06–11 of the paper give the proof.

## A paired experiment

Number eight spin-½ sites from 0 to 7. Join consecutive sites in a ring, including 7 to 0, with unit antiferromagnetic exchange. Add four chords with $J_{02}=J_{06}=2$, $J_{26}=k$, $J_{35}=t$. All weights are positive in the two sweeps. The Hamiltonian is $\sum_{i<j} J_{ij}\mathbf S_i\cdot\mathbf S_j$ at zero field. The only nonidentity site symmetry is the reflection $i\mapsto-i\bmod 8$. Superscripts give its sign.

| Fixed $k$ | Ground sectors as $t$ increases from 1 to 2 | Spin crossings | Lowest singlets exchange order |
|---|---|---|---|
| $1/2$ | $0^-\to1^+\to0^-$ | 1.388774, 1.680462 | Never |
| $1$ | $0^-\to1^+\to0^+$ | 1.223236, 1.605015 | 1.301683, above the triplet |

Positions are rounded. Ties include both adjacent sectors. Changing a single fixed exchange changes which singlet returns. The sweeps have one and five coincidences between opposite-parity singlets at all energies, respectively. **Both counts are odd.** Only the second changes the symmetry of the returning ground space. Counting intersections loses the energy ordering.

## What counts as a change

Use one fixed action $U$ of a group $G$ commuting with the Hamiltonians. Let $C$ denote a fixed Hermitian spin observable such as total spin squared. Assume that $C$ commutes with each Hamiltonian. When working within a spin sector we also require the symmetry to preserve it. A return at ordered samples $a,b,d$ means all ground vectors at the endpoints carry the chosen eigenvalue $s$ of $C$, while no nonzero ground vector at $b$ carries it. For $C=\mathbf S^2$ and $\hbar=1$, $s=S(S+1)$. The middle sample need not have a unique spin.

Let $V_a,V_d$ be the full ground spaces. Symmetry has returned precisely if a **single** linear isomorphism $F:V_a\to V_d$ satisfies $F U_a(g)=U_d(g) F$ for every $g$. This compares symmetry representations including multiplicities. Changes of wavefunction within equivalent copies are invisible. Restricting the group can hide a distinction. The abstract criterion allows any such observable. The reconstruction builds the total spin operator from the Pauli matrices.

## A quantitative criterion for arbitrary unitary actions

Write $\mathcal I$ for the space of all intertwiners $V_a\to V_d$. For finite-dimensional complex ground spaces and unitary actions of any group, Lean proves

$$
\min_{F\in\mathcal I}\dim\ker F
=\max_{X,Y:\ \forall F\in\mathcal I,\ F(X)\subseteq Y}
  (\dim X-\dim Y).
$$

Here $X\subseteq V_a$, $Y\subseteq V_d$ are linear subspaces. The return conceals a change **if and only if** the dimensions differ or the right side is positive. At equal dimensions the deficit counts how many dimensions of the old representation cannot be carried over even by the best symmetry-preserving map.

Choose a maximum-rank intertwiner $f$. Its kernel and the orthogonal complement of its image are invariant. Any intertwiner from the kernel into that complement must vanish, since it could otherwise be added to increase rank. Consequently every intertwiner sends the kernel into the image of $f$. To get the sharp witness, take $X$ to be the span of $Bv$ over all equivariant endomorphisms $B$ of $V_a$ and all $v\in\ker f$. Take $Y=f(X)$. For every intertwiner $A$, the vector $ABv$ lies in the image of $f$. An equivariant partial inverse $d$ gives $dABv\in X$ and $fdABv=ABv$. Thus $A(X)\subseteq Y$. Since $X$ contains the kernel, rank-nullity gives equality. Applied to any competing map on any such $X$, rank-nullity gives the opposite bound.

[Unitary proof](../../TetraStereo/Combinatorics/UniversalSpinUnitary.lean) · [Application to a spin return](../../TetraStereo/Combinatorics/UniversalSpinGeneral.lean)

At most $\dim V_a\dim V_d$ group elements suffice to impose all intertwining equations. Every additional independent constraint cuts the dimension of their solution space. This existence result does not supply an algorithm to find those elements for arbitrary infinite groups.

## A scalar test for finite groups

Let $P_E$ project onto the entire energy-$E$ subspace of a Hermitian $H$. The symmetry character there is $\operatorname{Tr}(U(g)P_E)$. By [finite-group character theory](https://ocw.mit.edu/courses/res-18-012-algebra-ii-student-notes-spring-2022/mit18_702s22_lect4.pdf#page=4), two complex representations are isomorphic exactly when all these values agree. [Our Lean proof](../../TetraStereo/Combinatorics/UniversalSpinCharacter.lean) uses a minimum-nullity map and averaging on the unmatched spaces. The [word bound](../../TetraStereo/Combinatorics/UniversalSpinWords.lean) shows that one can test products of generators of length strictly below $\dim(V_a)^2+\dim(V_d)^2$, provided the chosen alphabet generates every group element as a product.

The following calculation needs no eigenvectors. Let $N$ be the dimension of the full Hilbert space and define $m_i=\operatorname{Tr}(H^i)$ and $m_i(g)=\operatorname{Tr}(U(g)H^i)$. At a candidate real energy $E$ seek a polynomial $q$ of degree below $N$ with

$$
q(E)\ne0,\quad \sum_j q_jm_j\ne0,\quad
\sum_j q_j(m_{i+j+1}-E m_{i+j})=0\quad (0\le i<N).
$$

These conditions hold for some $q$ exactly at eigenvalues. Take the least one. With **any** accepted $q$,

$$
\chi_E(g)=\frac{\sum_j q_j m_j(g)}{q(E)} .
$$

Thus for a finite symmetry group a return conceals a change if and only if this scalar differs at the two endpoints for at least one group element. The identity counts the ground dimension. Ordinary moments through order $2N-1$ and twisted moments through order $N-1$ suffice. No optimality or efficient scaling in the number of sites is claimed.

To prove the test, observe that the residual equations say $(H-EI)q(H)$ is trace-orthogonal to each power through order $N-1$. A polynomial can isolate each eigenspace using those powers. Therefore the residual operator vanishes. The nonzero trace prevents an absent energy passing with $q(H)=0$. Conversely, divide the characteristic polynomial by the full power of $(X-E)$ that divides it. This gives one valid $q$, even at a multiple root. All valid choices satisfy $q(H)=q(E)P_E$.

[Filter](../../TetraStereo/Combinatorics/UniversalSpinFilter.lean) · [Moment equations](../../TetraStereo/Combinatorics/UniversalSpinAnnihilator.lean) · [Energy and character recovery](../../TetraStereo/Combinatorics/UniversalSpinMoments.lean) · [Spin comparison](../../TetraStereo/Combinatorics/UniversalSpinCriterion.lean)

## The exchange graph supplies the moments

For a linear combination $H=\sum_j w_j U(p_j)$ of site permutations on a product basis with $D$ local states, a permutation fixes a configuration precisely when the local state is constant on each cycle. Counting fixed sites as cycles, start with

$$
M_0(g)=D^{c(g)},\qquad M_{n+1}(g)=\sum_j w_j M_n(gp_j).
$$

Then $M_n(g)=m_n(g)$. The identity gives ordinary moments. For spin-½ exchange on distinct sites use $\mathbf S_i\cdot\mathbf S_j=(2P_{ij}-I)/4$, so both swaps and the identity enter with signed weights. This is a finite algebraic calculation. Related loop weights are familiar from [quantum Heisenberg loop representations](https://arxiv.org/pdf/1211.4141#page=3).

[Cycle count proof](../../TetraStereo/Combinatorics/UniversalSpinCycles.lean) · [Combined criterion](../../TetraStereo/Combinatorics/UniversalSpinResults.lean)

The combined cycle theorem takes the spin return as a hypothesis. The general operator criterion tests it using the spin observable. The [reconstruction theorem](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/lattice-reconstruction.md) additionally tests the return from mixed moments of spin square and the Hamiltonian. The cycle identity assumes a product basis and a linear combination of site permutations. An arbitrary Hamiltonian may require the more general trace or intertwiner test.

## When must an interior crossing occur?

A different endpoint representation can reflect a multiplicity change confined to an endpoint. To ask what the endpoints alone force, fix one spin and take the lowest energy in each of finitely many symmetry sectors as a continuous function of the control. Let $L$ and $R$ be the sets of minimizing labels at the two ends.

**Every continuous interpolation of the sector energies has an interior tie for the lowest energy at this spin if and only if $L\cap R=\varnothing$.**

For disjoint sets, the proof tracks the last appearances of winning labels to obtain a chronological chain of ties. If a label is shared, interpolate the energies linearly on $[0,1]$ and add $u(1-u)$ to every other label. The shared label then wins uniquely in the interior. The converse allows unrestricted continuous sector energies. A particular exchange graph may permit fewer paths. If the spin is absent throughout the open interval, all such ties are excited. Absence at one sample alone cannot locate the ties relative to the global ground level.

[Lean proof including both directions](../../TetraStereo/Combinatorics/UniversalSpinCrossing.lean)

## Eight-site evidence and its limits

The six replays use Python and SymPy. Run from the root of the extracted second edition.

~~~sh
python3 -B validation/check_spin_symmetry_return.py
python3 -B validation/check_spin_symmetry_triple.py
python3 -B validation/check_spin_cycle_moments.py
python3 -B validation/check_spin_crosscuts.py
python3 -B validation/check_spin_seam.py
python3 -B validation/check_spin_row_convention.py
~~~

1. **Two complete sweeps.** The fixed-projection calculation divides adjacent magnetization polynomials at each parity. Sector discriminants and isolated simple resultant zeros partition the two paths into cells. Comparing energies in each cell verifies the full ordering of the winners. There are 69 and 86 intersector events, respectively.
2. **Two distinct five-state points.** A highest-weight calculation with integer bounds and a contraction argument isolates a point near $(t,k)=(1.72338623,0.52371103)$ and another near $(0.97966637,1.92472147)$. Each has two singlets and an even triplet, so the dimension is $1+1+3$. Locally at the first, a cut just above the critical $k$ gives $1^+\to0^+\to0^-$. At the second, a cut just below the critical $k$ gives $0^-\to1^+\to0^+$. The respective middle branches disappear on the other side. These are local results. The second point is outside the two original sweeps. No exhaustive count of five-state points is claimed.
3. **Independent reconstruction.** The cycle calculation collects products in the permutation group of eight sites. Resolving magnetization uses the coefficient of $x^r$ in $\prod_C(1+x^{|C|})$ for $r$ down spins. Adjacent projection subtraction and parity projection give the sector traces. Newton identities reproduce all 54 sample polynomials. After an energy shift each varied parameter multiplies a matrix of rank at most five in each sector. A determinant is then of degree at most five in that parameter by column multilinearity. Agreement on a $6\times6$ grid identifies all nine bivariate polynomials. The replay checks all 324 comparisons.
4. **Independent projectors and transverse cuts.** [The Pauli reconstruction](../../validation/check_spin_crosscuts.py) gives all nine polynomials again from the spin-square operator on the zero-magnetization subspace. The switch of the lowest singlet occurs above a triplet for $t=3/2$ and at ground level for $t=2$ as $k$ increases. The printed width estimates use finite differences.
5. **Lattice check.** [Rewired graphs](../../validation/check_spin_seam.py) reproduce every weight count for all 40,320 permutations of the eight sites. Direct Smith factors and representative labels give all 11,936 lattice classes across 22 cases, one per cycle type.
6. **Changing the row set.** The [five-by-five example](../../validation/check_spin_row_convention.py) of Section 07 checks the two Smith forms. Adjoining one extra pair of signs preserves the span and halves the quotient order.

## The lattice correspondence

The earlier [decoder construction](https://github.com/graviterra/stereolib/blob/main/docs/research-notes/one-decoder.pdf) identifies a lattice quotient with component selections satisfying two parity equations. In the 32-by-32 instance a selection is one fixed eight-bit string, four free padding bits and two uniquely determined reserve bits. Thus the unweighted count is 16 times the binary spin trace. [UniversalSpinSeam](../../TetraStereo/Combinatorics/UniversalSpinSeam.lean) proves the reduced correspondence for any test on the physical bits and propagates the padding factor through the unrestricted moment recursion. The first preprint took the arithmetic identification as a written input. [The quotient proof](../../TetraStereo/Combinatorics/UniversalSpinIntegral.lean) now derives it for the explicit signed-row lattice. [Blocks.strings](../../TetraStereo/Combinatorics/UniversalSpinQuotient.lean) gives the equivalence from the actual quotient to fixed physical strings and free padding bits.

The historical record includes [Frobenius's original two-row polynomial, p. 525](https://faculty.fordham.edu/dswinarski/snchar/Frobenius1900.pdf#page=11), [exchange-inserted moments](https://arxiv.org/pdf/cond-mat/0110550#page=2) and the [semisimple matrix-space theorem](https://arxiv.org/pdf/1307.6429#page=21). The manuscript identifies the contribution of the combined test and the paired controls.

These eight-site certificates, the fixed-magnetization reduction and interpolation argument are separate from the general Lean theorems. No experimental assignment or historical priority is claimed. Claude Fable 5.2 independently proposed the ground-character test and the distinction between changed representations and disjoint endpoint support. Codex and collaborating agents developed the formal proofs, cycle calculation and eight-site examples.

## Verification

The focused entry point is `TetraStereo.Combinatorics.UniversalSpinRing`. The development run used Lean 4.28.0, cached dependencies, a 4 GiB process-tree limit and zero swap for each bounded build. The second edition rebuilt all 28 local modules in an isolated project using the external dependency cache. All nine package checkouts were clean at the pinned revisions. The [build record](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/verification/build.log) reports the enforced limits and peak memory. Kernel-only assertions reject proof holes, project axioms and native-evaluator axioms. The accepted standard logical principles are propext, Classical.choice and Quot.sound. No independent clean build of all dependencies is claimed.

Read [the build instructions](../../BUILDING.md) first. This planning command does not invoke Lean.

~~~sh
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalSpinRing
~~~

The index must include the sources. In a standalone extracted distribution initialize a new Git index there with `git init -q` and `git add -N -- TetraStereo` before inspecting the plan. Only use the helper in build mode inside an enforced aggregate memory limit including all descendants.
