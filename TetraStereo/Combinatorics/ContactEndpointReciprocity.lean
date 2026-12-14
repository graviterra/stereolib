import TetraStereo.Combinatorics.ContactBranchParity

/-! # Reciprocal responses of endpoint pairs

A change is written as a reading change `x` and a first-endpoint change
`h`. The second endpoint changes by `h + x` over the binary field.
The preferred reading provides a center for polarizing the score, even
when the observed rows admit several lifts and are not closed under sums.
-/

namespace TetraStereo.Combinatorics.ContactEndpointReciprocity

open Finset ContactBranchParity

variable {I : Type*}

def add (x y : I → Bool) (i : I) := x i ^^ y i

variable [Fintype I]

/-- Number of common ones, before reducing modulo two. -/
def dot (x y : I → Bool) : ℤ := ∑ i, bit (x i && y i)

def intersection (x h y k : I → Bool) : ℤ :=
  dot h k + dot (add h x) (add k y)

private theorem arm {a : ℤ} (ha : a % 2 = 1) (r u v : Bool) :
    8 ∣ signed (r ^^ (u ^^ v)) a - signed (r ^^ u) a -
      signed (r ^^ v) a + signed r a - 4 * bit (u && v) := by
  cases r <;> cases u <;> cases v <;> simp [signed, bit] <;> omega

private theorem split_term (a b : ℤ) (r z : Bool) :
    term a b r z = signed z a + signed (z ^^ r) b := by
  cases r <;> cases z <;> simp [term, signed] <;> omega

private theorem xor_shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem pair {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (r z x h y k : Bool) :
    8 ∣ term a b (r ^^ (x ^^ y)) (z ^^ (h ^^ k)) -
      term a b (r ^^ x) (z ^^ h) - term a b (r ^^ y) (z ^^ k) +
      term a b r z - 4 * (bit (h && k) + bit ((h ^^ x) && (k ^^ y))) := by
  simp only [split_term]
  rw [xor_shuffle z (h ^^ k) r (x ^^ y), xor_shuffle h k x y,
      xor_shuffle z h r x, xor_shuffle z k r y]
  have := arm ha z h k
  have := arm hb (z ^^ r) (h ^^ x) (k ^^ y)
  omega

variable {a b : I → ℤ} {r z x h y k : I → Bool}

/-- The mixed score difference measures the overlap of the two endpoint masks. -/
theorem polarization (ha : ∀ i, a i % 2 = 1) (hb : ∀ i, b i % 2 = 1)
    (r z x h y k : I → Bool) :
    8 ∣ score a b (add r (add x y)) (add z (add h k)) -
      score a b (add r x) (add z h) - score a b (add r y) (add z k) +
      score a b r z - 4 * intersection x h y k := by
  unfold score intersection dot
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_add_distrib, ← sum_sub_distrib]
  exact dvd_sum fun i _ => pair (ha i) (hb i) (r i) (z i) (x i) (h i) (y i) (k i)

/-- Only the four indicated scores are required to agree. -/
theorem even_intersection (ha : ∀ i, a i % 2 = 1) (hb : ∀ i, b i % 2 = 1)
    (hx : score a b (add r x) (add z h) % 8 = score a b r z % 8)
    (hy : score a b (add r y) (add z k) % 8 = score a b r z % 8)
    (hxy : score a b (add r (add x y)) (add z (add h k)) % 8 = score a b r z % 8) :
    intersection x h y k % 2 = 0 := by
  have := polarization ha hb r z x h y k
  omega

theorem responses (zero : intersection x h y k % 2 = 0) :
    (dot h y + dot k x) % 2 = dot x y % 2 := by
  have eq : 2 ∣ intersection x h y k - (dot h y + dot k x) + dot x y := by
    unfold intersection dot
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply dvd_sum
    intro i _
    unfold add
    cases h i <;> cases x i <;> cases k i <;> cases y i <;> decide
  omega

/-- The binary span of observed differences, in reading / first-bit coordinates. -/
inductive Span (table : (I → Bool) → (I → Bool) → Prop) :
    (I → Bool) → (I → Bool) → Prop
  | zero : Span table (fun _ => false) (fun _ => false)
  | diff {r z s w} : table r z → table s w → Span table (add r s) (add z w)
  | sum {r z s w} : Span table r z → Span table s w → Span table (add r s) (add z w)

variable {table : (I → Bool) → (I → Bool) → Prop}

/-- An even change orthogonal to all paired flips in the difference span.
This tests all of the kernel, so no choice of basis or orientation is needed. -/
def Neutral (table : (I → Bool) → (I → Bool) → Prop) (x : I → Bool) : Prop :=
  weight x % 2 = 0 ∧ ∀ g, Span table (fun _ => false) g → dot g x % 2 = 0

private theorem weight_add (x y : I → Bool) :
    (weight (add x y) - weight x - weight y) % 2 = 0 := by
  apply Int.emod_eq_zero_of_dvd
  unfold weight
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  unfold add
  cases x i <;> cases y i <;> decide

private theorem dot_add (x y z : I → Bool) :
    (dot (add x y) z - dot x z - dot y z) % 2 = 0 := by
  apply Int.emod_eq_zero_of_dvd
  unfold dot
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  unfold add
  cases x i <;> cases y i <;> cases z i <;> decide

theorem Neutral.add_closed (hx : Neutral table x) (hy : Neutral table y) :
    Neutral table (add x y) := by
  constructor
  · have := hx.1
    have := hy.1
    have := weight_add x y
    omega
  intro g hg
  have eq : 2 ∣ dot g (add x y) - dot g x - dot g y := by
    unfold dot
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply dvd_sum
    intro i _
    unfold add
    cases g i <;> cases x i <;> cases y i <;> decide
  have := hx.2 g hg
  have := hy.2 g hg
  omega

omit [Fintype I] in
private theorem cancel (x y : I → Bool) : add x (add x y) = y := by
  funext i
  unfold add
  cases x i <;> cases y i <;> rfl

omit [Fintype I] in
private theorem same_reading (u : Span table x h) (v : Span table x k) :
    Span table (fun _ => false) (add h k) := by
  have eq : add x x = fun _ => false := by
    funext i
    unfold add
    cases x i <;> rfl
  exact eq ▸ Span.sum u v

/-- Pairing a lift against a neutral reading change is independent of the lift. -/
theorem response_independent (hy : Neutral table y) (u : Span table x h)
    (v : Span table x k) : dot h y % 2 = dot k y % 2 := by
  have := hy.2 _ (same_reading u v)
  have := dot_add h k y
  omega

private theorem flip {a b : ℤ} (ha : a % 2 = 1) {r : Bool}
    (hr : (a + signed r b) % 4 = 0) (x h k : Bool) :
    8 ∣ term a b (r ^^ x) h - term a b (r ^^ x) k - 4 * bit ((h ^^ k) && x) := by
  cases x
  · simpa [bit] using unchanged hr k h
  cases r <;> cases h <;> cases k <;> simp [term, signed, bit] at hr ⊢ <;> omega

/-- Every even reading occurs and every observed row passes the odd equation. -/
structure Passes (table : (I → Bool) → (I → Bool) → Prop) (a b : I → ℤ) : Prop where
  oddA : ∀ i, a i % 2 = 1
  oddB : ∀ i, b i % 2 = 1
  cover : ∀ r, weight r % 2 = 0 → ∃ z, table r z
  vanish : ∀ r z, table r z → score a b r z % 8 = 0

/-- Center at the preferred reading, whose paired reversals cost zero modulo
eight. Above a neutral change from this center the score vanishes for every
lift in the span, including lifts absent from the table. -/
theorem centered_scores (p : Passes table a b) :
    ∃ r z, score a b r z % 8 = 0 ∧
      ∀ x h, Neutral table x → Span table x h → score a b (add r x) (add z h) % 8 = 0 := by
  obtain ⟨w, hw⟩ := p.cover (fun _ => false) (by simp [weight, bit])
  let r := fun i => preferred (a i) (b i)
  have hr : weight r % 2 = 0 := by
    simpa [r, weight, bit] using preferred_parity p.oddA p.oddB (p.vanish _ _ hw)
  obtain ⟨z, hz⟩ := p.cover r hr
  refine ⟨r, z, p.vanish _ _ hz, ?_⟩
  intro x h hx u
  have hrx : weight (add r x) % 2 = 0 := by
    have := weight_add r x
    have := hx.1
    omega
  obtain ⟨k, hk⟩ := p.cover _ hrx
  have v : Span table x (add z k) := by
    have v := Span.diff hz hk
    rwa [cancel] at v
  have g : Span table (fun _ => false) (add (add z h) k) := by
    have eq : add h (add z k) = add (add z h) k := by
      funext i
      unfold add
      cases h i <;> cases z i <;> cases k i <;> rfl
    rw [← eq]
    exact same_reading u v
  have d : 8 ∣ score a b (add r x) (add z h) - score a b (add r x) k -
      4 * dot (add (add z h) k) x := by
    unfold score dot
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    exact dvd_sum fun i _ => flip (p.oddA i) (preferred_zero (p.oddA i) (p.oddB i))
      (x i) (add z h i) (k i)
  have := hx.2 _ g
  have := p.vanish _ _ hk
  omega

theorem neutral_intersection (p : Passes table a b) (hx : Neutral table x)
    (hy : Neutral table y) (u : Span table x h) (v : Span table y k) :
    intersection x h y k % 2 = 0 := by
  obtain ⟨r, z, hz, zero⟩ := centered_scores p
  exact even_intersection p.oddA p.oddB ((zero _ _ hx u).trans hz.symm)
    ((zero _ _ hy v).trans hz.symm)
    ((zero _ _ (hx.add_closed hy) (.sum u v)).trans hz.symm)

/-- Reciprocity for arbitrary lifts of two even zero-charge reading changes. -/
theorem reciprocity (p : Passes table a b) (hx : Neutral table x)
    (hy : Neutral table y) (u : Span table x h) (v : Span table y k) :
    (dot h y + dot k x) % 2 = dot x y % 2 :=
  responses (neutral_intersection p hx hy u v)

theorem disjoint_responses (p : Passes table a b) (hx : Neutral table x)
    (hy : Neutral table y) (u : Span table x h) (v : Span table y k)
    (disjoint : ∀ i, (x i && y i) = false) :
    dot h y % 2 = dot k x % 2 := by
  have eq : dot x y = 0 := by simp [dot, disjoint, bit]
  have := reciprocity p hx hy u v
  omega

theorem lift_exists (p : Passes table a b) (hx : weight x % 2 = 0) :
    ∃ h, Span table x h := by
  obtain ⟨w, hw⟩ := p.cover (fun _ => false) (by simp [weight, bit])
  obtain ⟨z, hz⟩ := p.cover x hx
  refine ⟨add w z, ?_⟩
  have eq : add (fun _ => false) x = x := by funext i; simp [add]
  exact eq ▸ Span.diff hw hz

/-- The response measured against a neutral change is additive even if
different lifts are chosen independently at the three inputs. -/
theorem response_additive {s t : I → Bool} (hy : Neutral table y)
    (u : Span table x h) (v : Span table s k) (w : Span table (add x s) t) :
    dot t y % 2 = (dot h y + dot k y) % 2 := by
  rw [response_independent hy w (.sum u v)]
  have := dot_add h k y
  omega

variable [DecidableEq I]

def twoSites (i j : I) := toggle (fun _ => false) i j

theorem dot_twoSites (h : I → Bool) {i j : I} (ij : i ≠ j) :
    dot h (twoSites i j) % 2 = bit (h i ^^ h j) := by
  have e : dot h (twoSites i j) = bit (h i) + bit (h j) := by
    unfold dot
    calc
      _ = ∑ t : I, ((if t = i then bit (h i) else 0) +
          (if t = j then bit (h j) else 0)) := by
        apply sum_congr rfl
        intro t _
        by_cases hi : t = i
        · subst t
          simp [twoSites, toggle, ij]
        by_cases hj : t = j
        · subst t
          simp [twoSites, toggle, ij.symm]
        simp [twoSites, toggle, hi, hj, bit]
      _ = _ := by simp [sum_add_distrib]
  rw [e]
  cases h i <;> cases h j <;> decide

/-- Two sites with the same evaluation on all paired flips form a
neutral change together. -/
theorem neutral_twoSites {i j : I} (ij : i ≠ j)
    (agree : ∀ g, Span table (fun _ => false) g → g i = g j) :
    Neutral table (twoSites i j) := by
  constructor
  · simpa [weight, bit, twoSites] using toggle_parity (fun _ => false) ij
  intro g hg
  rw [dot_twoSites g ij, agree g hg]
  cases g j <;> decide

/-- Changing readings at i,j affects the relative first signs at s,t
exactly when the reverse substitution affects the relative signs at i,j. -/
theorem relative_signs (p : Passes table a b) {i j s t : I}
    (ij : i ≠ j) (st : s ≠ t) (is' : i ≠ s) (it : i ≠ t) (js : j ≠ s) (jt : j ≠ t)
    (left : ∀ g, Span table (fun _ => false) g → g i = g j)
    (right : ∀ g, Span table (fun _ => false) g → g s = g t)
    (u : Span table (twoSites i j) h) (v : Span table (twoSites s t) k) :
    (h s ^^ h t) = (k i ^^ k j) := by
  have d : ∀ a, (twoSites i j a && twoSites s t a) = false := by
    intro a
    by_cases ai : a = i
    · subst a
      simp [twoSites, toggle, is', it]
    by_cases aj : a = j
    · subst a
      simp [twoSites, toggle, js, jt]
    simp [twoSites, toggle, ai, aj]
  have eq := disjoint_responses p (neutral_twoSites ij left) (neutral_twoSites st right) u v d
  rw [dot_twoSites h st, dot_twoSites k ij] at eq
  cases e : h s ^^ h t <;> cases f : k i ^^ k j <;> simp [e, f, bit] at eq ⊢

end TetraStereo.Combinatorics.ContactEndpointReciprocity
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.polarization
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.even_intersection
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.responses
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.Neutral.add_closed
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.response_independent
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.centered_scores
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.neutral_intersection
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.reciprocity
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.disjoint_responses
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.lift_exists
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.response_additive
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.dot_twoSites
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.neutral_twoSites
assert_kernel_only TetraStereo.Combinatorics.ContactEndpointReciprocity.relative_signs
