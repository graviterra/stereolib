# Two follow-up arguments for the six-ring note

These are draft mathematical arguments developed during the literature review. They require independent review and their priority is unknown. Existing Lean checks cover selected parts of [the original note](https://github.com/graviterra/stereolib/blob/52ba0d1a9ece09cd0855cf6959b206ca0a663fe4/docs/research-notes/cages-note.pdf), subject to its proof boundaries. Neither extension below has been formalized.

## W03. A shorter obstruction for every sufficiently long strip

Take the carbon strip of the note, with unit bonds, tetrahedral angles, distinct vertices, straight bonds meeting only at shared endpoints and free torsions. The recorded signs are the L−1 interior hands on rail A. For a fixed inclusive lower bound 0 ≤ r ≤ 1 on nonbonded distances, let a(L,r) be the least k allowing exact membership tests by a conjunction of conditions on at most k recorded signs each. Different tests may inspect different scattered sets. Auxiliary variables are excluded.

**Proposed bound.** For every integer k ≥ 0, set

    q = ceil((2k−1)/7),    L₀ = 40q+32.

For **every** L ≥ L₀ there is a single impossible full sign word on this strip, all of whose restrictions to at most k entries extend on the same strip. Each repair attains minimum separation at least one for all distinct vertices. Thus a(L,r) > k. For every L ≥ 32, putting Q = floor((L−32)/40) gives

    a(L,r) ≥ 1 + floor((7Q+1)/2).

In particular the lower bound grows as (7/80)L + O(1). The trivial upper bound is L−1. The constants could improve further. There is no assertion of optimality.

### What changes relative to the original proof

Sections 3–5 of the note already give the planar representation, the minimal polynomial of the turn, the idea of closing one long word and repairing it in disjoint places, and an obstruction at L = 132(k+2). Linear growth on that sequence follows immediately. Even a linear lower bound at intervening lengths should receive little independent weight. The final zigzag in the original construction also admits an alternating continuation, and its directions stay within the projection estimates. The quantitative change here is a shorter closing polynomial and two three-turn repair intervals, with a single spacing argument for all lengths. At k = 20 this gives 272 rail steps in place of 2,904 for the displayed witnesses.

### Representation and forced collision

Use an oriented Euclidean plane and z = (1+i√8)/3. A step of exponent j is the unit vector zʲ. Consecutive exponents differ by ±1, so differences encode turns, hence the specified hands in the note's neighbour order. Set y₀ = 0 and yᵢ₊₁ = yᵢ + uᵢ with uᵢ the steps. For a perpendicular vector t of squared length 2/3, use Aᵢ = yᵢ + t, Bᵢ = yᵢ − t and Xᵢ = yᵢ + hᵢ with hᵢ = (uᵢ₋₁−uᵢ)/2. Two virtual steps specify the terminal X sites. By the alignment result of the note, every spatial solution has this form up to pose, and the full sequence of interior signs determines the rail up to pose.

Write (j,l)^b for b repetitions of an exponent pair. Put e = 3q+3 and m = 7q+4. Use the first L₀ steps

    (0,1)^e  (2,1)^m  (2,3)^2  (4,3)^m  (4,5)^e .

Indeed 4e+4m+4 = 40q+32. Their displacement equals (1+z)P(z), where

    P(x) = e + mx + 2x² + mx³ + ex⁴
         = (3x²−2x+3)((q+1)+(3q+2)x+(q+1)x²).

The first factor vanishes at z. Therefore A₀ = A_{L₀} and likewise on B, impossible irrespective of the terminal X sites. For L > L₀ continue with L−L₀ entries of 4,5,4,5,… . The collision persists for every extension.

### Disjoint repairs

For each j = 0,…,k choose a = 2j+1. Then 1 ≤ a ≤ m−2, since 7q ≥ 2k−1. Replace the five blocks by

    (0,1)^e  Rₐ  (0,1)^2  Rₐ  (0,1)^e ,
    Rₐ = (2,1)^a (0,1) (0,−1)^(m−a−1).

Append a tail of the same length as before from 0,1,0,1,… . Extend the alternation at both ends by one virtual step. All block boundary turns and the entire tail of turns agree with the impossible word. In each even-length R block the original turn pattern is that of alternating high and low exponents. Number each turn by the zero-based index of the step **entered** within its block. Only the turns at offsets 2a, 2a+1, 2a+2 change. They change from +,−,+ to −,+,−. The entire word changes on six entries. Increasing j shifts each triple by four, hence the k+1 sets of changes are pairwise disjoint. Any k chosen positions leave at least one such set untouched.

### Separation proof

Within each rung the two unit bonds and the rail separation √(8/3) suffice. For adjacent rungs, project onto their common rail step. Projected separation is 1 for two rail sites, 4/3 with one X and 5/3 with two X sites. For d = j−i ≥ 2 consider the exponent window from step i−1 through j, including virtual steps when needed.

* If the window lies in three consecutive exponents, project on the unit direction of their middle exponent. The projected steps alternate between 1 and 1/3. Thus the two h corrections project to ±1/3, with the same sign for even d. At even d the rail advance is 2d/3, with a possible loss of at most 1/3. At odd d it is at least (2d−1)/3, with a possible loss of at most 2/3. The resulting lower bounds start at 1 for d = 2 and d = 3.
* Otherwise the window contains both −1 and 2. Read just those two extreme symbols in their original order and choose adjacent unequal symbols in this subsequence. Going from 2 to −1 crosses the four intervening steps 1,0,1,0 inside Rₐ. Going from −1 to 2 crosses the four steps 0,1,0,1 separating the two R blocks. In either direction those four steps lie between i and j−1, even if the extreme symbols themselves occur at i−1 and j. Project by dot product with n = 3(1+z)/4, of squared norm 3/2. Exponents 0,1 contribute 1 each, while −1,2 contribute −1/3. Negative contributions are never consecutive. Each additional prefix or suffix contributes at least −1/3. Hence the rail advance has dot product at least 4−2/3. Each h correction costs at most 2/3. The resulting dot product is at least 2, greater than the norm of n.

Thus all distinct sites stay at least one unit apart. Two unit segments crossing at an interior point would have some pair of endpoints closer than one by the strict triangle inequality. Collinear overlap or a nonincident vertex landing in a segment interior also violates this bound. The repaired words are genuine embeddings. This finishes the proposed argument.

## W08. The adamantane certificate for every subdivided complete graph

**Proposed statement.** Subdivide each edge of the complete graph Kₙ once, n ≥ 3. Measure bonds and all unordered vertex pairs at graph distance two, each pair once. In any real inner product space, if each bond length is at most 1 and each two-step squared distance is at least 2n/(n−1), the original vertices form a regular simplex of circumradius one. Taking its centroid as origin, the vertex on edge ij is pᵢ+pⱼ. This is possible in dimension at least n−1. For arbitrary data with the original points centered, set eᵢⱼ = xᵢⱼ−pᵢ−pⱼ and

    Sₙ = n Σ_bonds d² − Σ_two-step d² .

Then the sharp individual bound is

    ‖eᵢⱼ‖² ≤ (1/2 − (n−1)/n²) Sₙ .

The case n = 4 recovers the 5/16 constant in §13 of the note. Larger n are a mathematical extension, without a claim about chemical valence. The underlying positive-semidefinite stress criterion is classical. See [Connelly and Gortler, Theorem 11.1](https://pi.math.cornell.edu/~connelly/pdf/10.1007_s00454-015-9670-5.pdf#page=18).

### Proof and sharpness

Write m = n(n−1)/2. Let B be the n by m unsigned vertex-edge incidence matrix of Kₙ. Use vector-valued arrays p on the original vertices and x on the subdividing vertices. Translate **both** arrays by the centroid of the original vertices before setting e = x−Bᵀp. In uncentered coordinates this means eᵢⱼ = xᵢⱼ−pᵢ−pⱼ+centroid(p).

A bond sum has the expansion

    Σ_bonds d² = (n−1)‖p‖² − 2⟨p,Bx⟩ + 2‖x‖².

Two-step pairs among the originals contribute n‖p‖², by centering. Two-step pairs among subdividing vertices are pairs of incident edges. Summing over each star contributes in total 2(n−1)‖x‖²−‖Bx‖². Since BBᵀ = (n−2)I+J with J the all-ones matrix and Jp = 0, substitution yields

    Sₙ = n(n−2)‖p‖² − 2n⟨p,Bx⟩ + 2‖x‖² + ‖Bx‖²
       = 2‖e‖² + ‖Be‖² .

There are 2m bonds and m(n−1) two-step pairs. The bounds imply Sₙ ≤ 2mn − m(n−1)·2n/(n−1) = 0. Every constraint is tight and e is zero. The original vertices therefore have equal pairwise distances, giving the required regular simplex. Conversely its centered vertices and their pairwise sums attain all bounds. All calculations use finite spans only.

For the sharp constant put M = 2I+BᵀB. Direct multiplication using BBᵀ gives

    M⁻¹ = (I − Bᵀ(I−J/(2n))B/n)/2 .

Every diagonal entry is cₙ = 1/2−(n−1)/n² since every column of B contains two ones. Cauchy–Schwarz in the M inner product, applied to the coordinate functional for edge ij, gives the bound. For equality choose an arbitrary nonzero vector v and take e on all edges to be the ij column of M⁻¹ times v. Then eᵢⱼ = cₙv and Sₙ = cₙ‖v‖². These errors can be assigned freely in the arbitrary-data problem by setting x = Bᵀp + e. Sharpness concerns arbitrary data. Under the one-sided bounds every error vanishes.

## Reproducible finite checks

Executed as separate Python snippets with assertions enabled, Python 3.14.4 and SymPy 1.14.0. No Lean command was used. These are checks on the formulas. The general quantifiers require the arguments above.

**W03.** For k = 0 through 15 and tails of length 0, 1, 2 and 39, the check recomputes prefix closure and disjoint change sets. It checks every pair of rungs and all site-type combinations up to the vertical symmetry. Within-rung distances are fixed by construction. Output was `544 repairs`.

```python
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
from itertools import pairwise

# z=(1+i*sqrt(8))/3. Each power is represented by two integers
# (x,y) in the basis (1,i*sqrt(8)), with common denominator D.
D=2*3**5
power={0:(D,0)}
for j in range(1,6):
    x,y=power[j-1]
    power[j]=((x-8*y)//3,(x+y)//3)
power[-1]=(D//3,-D//3)
assert all(x*x+8*y*y==D*D for x,y in power.values())

def turns(steps):
    ds=[b-a for a,b in pairwise(steps)]
    assert all(abs(t)==1 for t in ds)
    return ds

def check(k,tail):
    q=(2*k+5)//7  # ceiling of (2*k-1)/7, including k=0
    e,m=3*q+3,7*q+4
    w=[0,1]*e+[2,1]*m+[2,3]*2+[4,3]*m+[4,5]*e
    assert len(w)==40*q+32
    assert tuple(map(sum,zip(*(power[j] for j in w))))==(0,0)
    w+=([4,5]*((tail+1)//2))[:tail]
    old=turns(w)
    changed=set()
    for a in range(1,2*k+2,2):
        b=[2,1]*a+[0,1]+[0,-1]*(m-a-1)
        r=[0,1]*e+b+[0,1]*2+b+[0,1]*e
        r+=([0,1]*((tail+1)//2))[:tail]
        assert len(r)==len(w)
        change={i for i,(u,v) in enumerate(zip(old,turns(r))) if u!=v}
        assert len(change)==6 and not (change & changed)
        changed.update(change)
        x=y=0
        layers=[]
        for (ax,ay),(bx,by) in pairwise(power[j] for j in [1]+r+[tail%2]):
            # Rail points have the same planar coordinates. Their
            # vertical separation only increases squared distance.
            layers.append((x,y,x+(ax-bx)//2,y+(ay-by)//2))
            x+=bx
            y+=by
        assert len(layers)==len(w)+1
        low=2*D**2
        for i,(x,y,s,t) in enumerate(layers):
            for u,v,c,d in layers[:i]:
                low=min(low,(x-u)**2+8*(y-v)**2,
                    (s-c)**2+8*(t-d)**2,
                    (x-c)**2+8*(y-d)**2+2*D**2//3,
                    (s-u)**2+8*(t-v)**2+2*D**2//3)
        assert low==D**2
    return k+1
print(sum(check(k,t) for k in range(16) for t in (0,1,2,39)), "repairs")
```

**W08.** For n = 3 through 12 the check constructs the full quadratic form from bonds and two-step pairs. It compares coefficients with the factored identity, then verifies the inverse and diagonal. Output was `10 exact matrix identities and inverses`.

```python
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
import sympy as s
from itertools import combinations

for n in range(3,13):
    pairs=list(combinations(range(n),2))
    m=len(pairs)
    B=s.Matrix(n,m,lambda i,j:int(i in pairs[j]))
    M=2*s.eye(m)+B.T*B
    N=(s.eye(m)-B.T*(s.eye(n)-s.ones(n)/(2*n))*B/n)/2
    assert M*N==s.eye(m)
    assert set(N.diagonal())=={s.Rational(1,2)-s.Rational(n-1,n*n)}
    # Energy matrix in the original, uncentered coordinates.
    A=s.zeros(n+m)
    def term(i,j,weight):
        A[i,i]+=weight
        A[j,j]+=weight
        A[i,j]-=weight
        A[j,i]-=weight
    for j,(u,v) in enumerate(pairs):
        term(u,n+j,n)
        term(v,n+j,n)
        term(u,v,-1)
    for i,j in combinations(range(m),2):
        if set(pairs[i])&set(pairs[j]):
            term(n+i,n+j,-1)
    E=(-B.T+s.ones(m,n)/n).row_join(s.eye(m))
    assert A==E.T*M*E
print("10 exact matrix identities and inverses")
```
