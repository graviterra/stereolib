import TetraStereo.Combinatorics.ContactXor

/-! # Eliminating virtual sites from sparse parity checks

Rows have at most three sites, with one distinct physical representative
per row. A designated row for a virtual site contains no other virtual
site. Solve that row for its virtual value and substitute into all other
rows. The substituted value need not be a sign or even a bit. Its parity
recovers the missing binary coordinate. Conversely an accepted binary
completion already gives integer values realizing all rows simultaneously.
-/

namespace TetraStereo.Combinatorics.ContactVirtual

open Finset ContactXor

variable {I V J : Type*} [DecidableEq I] [DecidableEq V]
  {A : J → Finset (I ⊕ V)} {p : J → I} {row : V → J}

def Valid (A : J → Finset (I ⊕ V)) (x : I ⊕ V → Bool) : Prop :=
  ∀ j, (∑ a ∈ A j, bit x a) % 2 = 0

def Defines (A : J → Finset (I ⊕ V)) (row : V → J) : Prop :=
  ∀ v, Sum.inr v ∈ A (row v) ∧ ∀ w, Sum.inr w ∈ A (row v) → w = v

def rest (A : J → Finset (I ⊕ V)) (p : J → I) (j : J) :=
  (A j).erase (Sum.inl (p j))

def Check (A : J → Finset (I ⊕ V)) (p : J → I)
    (d : I ⊕ V → ℤ) (u : I → ℤ) (g : ℤ) (j : J) : Prop :=
  u (p j) + (∑ a ∈ rest A p j, d a) = g

/-- Explicit formula using only physical half-sums and half-differences
and the common sign. The sum here has at most one term in a sparse row. -/
def substitute (A : J → Finset (I ⊕ V)) (p : J → I) (row : V → J)
    (d u : I → ℤ) (g : ℤ) (v : V) : ℤ :=
  g - u (p (row v)) -
    ∑ a ∈ (rest A p (row v)).erase (Sum.inr v), Sum.elim d (fun _ => 0) a

/-- Only physical signs occur in these conditions. All defining equations
are omitted, and every other virtual occurrence uses the same formula. -/
def Reduced (A : J → Finset (I ⊕ V)) (p : J → I) (row : V → J)
    (d u : I → ℤ) (g : ℤ) : Prop :=
  ∀ j, j ∉ Set.range row →
    Check A p (Sum.elim d (substitute A p row d u g)) u g j

private theorem defining (defs : Defines A row) (d u : I → ℤ) (z : V → ℤ)
    (g : ℤ) (v : V) :
    Check A p (Sum.elim d z) u g (row v) ↔ z v = substitute A p row d u g v := by
  have mem : Sum.inr v ∈ rest A p (row v) :=
    mem_erase.mpr ⟨by simp,(defs v).1⟩
  have same : (∑ a ∈ (rest A p (row v)).erase (Sum.inr v), Sum.elim d z a) =
      ∑ a ∈ (rest A p (row v)).erase (Sum.inr v), Sum.elim d (fun _ => 0) a := by
    apply sum_congr rfl
    intro a ha
    cases a with
    | inl => rfl
    | inr w =>
      obtain ⟨ne,h⟩ := mem_erase.mp ha
      exact (ne (congrArg Sum.inr ((defs v).2 w (mem_erase.mp h).2))).elim
  rw [Check, ← sum_erase_add _ _ mem, same, Sum.elim_inr, substitute]
  omega

/-- Direct substitution is exact over the integers before any reduction
modulo two. No bound on the intermediate virtual values is imposed. -/
theorem eliminate_iff (defs : Defines A row) (p : J → I) (d u : I → ℤ) (g : ℤ) :
    (∃ z : V → ℤ, ∀ j, Check A p (Sum.elim d z) u g j) ↔ Reduced A p row d u g := by
  constructor
  · rintro ⟨z,h⟩
    have eq : z = substitute A p row d u g :=
      funext fun v => (defining defs d u z g v).mp (h _)
    subst z
    exact fun j _ => h j
  · intro h
    refine ⟨substitute A p row d u g,fun j => ?_⟩
    by_cases hj : j ∈ Set.range row
    · obtain ⟨v,rfl⟩ := hj
      exact (defining defs d u _ g v).mpr rfl
    · exact h j hj

private theorem parity_sum {x : I ⊕ V → Bool} {d : I ⊕ V → ℤ}
    (eq : ∀ a, d a % 2 = bit x a) (S : Finset (I ⊕ V)) :
    (∑ a ∈ S, d a) % 2 = (∑ a ∈ S, bit x a) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have := eq i
    omega

/-- Even unbounded virtual values yield a genuine binary completion. -/
theorem project (hp : ∀ j, Sum.inl (p j) ∈ A j) {s t : I → ℤ} {e : I → Bool}
    (enc : Encodes e s t) {g : ℤ} (hg : Sign g) (z : V → ℤ)
    (ok : ∀ j, Check A p (Sum.elim (D s t) z) (U s t) g j) :
    ∃ q : V → Bool, Valid A (Sum.elim e q) := by
  let q := fun v => decide (z v % 2 = 1)
  let d := Sum.elim (D s t) z
  let x := Sum.elim e q
  have parity (a) : d a % 2 = bit x a := by
    cases a with
    | inl i =>
      have pair := pair_of_signs enc i
      change D s t i % 2 = bit e i
      cases he : e i <;> simp [Pair,Sign,he,bit] at pair ⊢ <;> omega
    | inr v =>
      change z v % 2 = if q v then 1 else 0
      simp only [q,decide_eq_true_eq]
      split <;> omega
  refine ⟨q,fun j => ?_⟩
  rw [← parity_sum parity, ← sum_erase_add _ _ (hp j)]
  change ((∑ a ∈ rest A p j, d a) + D s t (p j)) % 2 = 0
  have roweq : U s t (p j) + (∑ a ∈ rest A p j, d a) = g := ok j
  have pair := pair_of_signs enc (p j)
  unfold Sign at hg
  cases he : e (p j) <;> simp only [Pair,he,if_true,Bool.false_eq_true,if_false,Sign] at pair <;>
    omega

omit [DecidableEq I] [DecidableEq V] in
private theorem short_sum (x : I ⊕ V → Bool) (S : Finset (I ⊕ V)) :
    0 ≤ (∑ a ∈ S, bit x a) ∧ (∑ a ∈ S, bit x a) ≤ (S.card : ℤ) := by
  have bounds (a : I ⊕ V) : 0 ≤ bit x a ∧ bit x a ≤ 1 := by
    unfold bit
    split <;> decide
  have h := sum_le_sum (s := S) (fun a _ => (bounds a).2)
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  exact ⟨sum_nonneg (fun a _ => (bounds a).1),h⟩

private theorem signed (e : Bool) (d u : ℤ)
    (hd : d = if e then 1 else 0) (h : Pair e d u) :
    Sign (d+u) ∧ Sign (u-d) ∧ (e = true ↔ d+u ≠ u-d) := by
  cases e <;> simp [Pair,Sign] at hd h ⊢ <;> omega

/-- Given a binary completion, put each endpoint difference equal to
its bit and assign the residual to its unique physical representative. -/
theorem realize (hp : ∀ j, Sum.inl (p j) ∈ A j) (inj : Function.Injective p)
    (small : ∀ j, (A j).card ≤ 3) (k : I) (free : ∀ j, p j ≠ k)
    {e : I → Bool} {q : V → Bool} (ok : Valid A (Sum.elim e q)) :
    ∃ s t : I → ℤ, Encodes e s t ∧
      ∀ j, Check A p (Sum.elim (D s t) (bit q)) (U s t) (s k) j := by
  classical
  let x := Sum.elim e q
  let rem := fun j => ∑ a ∈ rest A p j, bit x a
  let u := fun i => if h : ∃ j, p j = i then 1 - rem h.choose else 1 - bit e i
  have assigned (j) : u (p j) = 1 - rem j := by
    have h : ∃ l, p l = p j := ⟨j,rfl⟩
    simp only [u,dif_pos h,inj h.choose_spec]
  have pair (i) : Pair (e i) (bit e i) (u i) := by
    by_cases hi : ∃ j, p j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [assigned]
      have len : (rest A p j).card ≤ 2 := by
        rw [rest,card_erase_of_mem (hp j)]
        have := small j
        omega
      have lo : 0 ≤ rem j := (short_sum x _).1
      have hi : rem j ≤ ((rest A p j).card : ℤ) := (short_sum x _).2
      have par := ok j
      rw [← sum_erase_add _ _ (hp j)] at par
      change (rem j + bit e (p j)) % 2 = 0 at par
      cases he : e (p j) <;> simp [Pair, Sign, bit, he] at par ⊢ <;> omega
    · simp only [u,dif_neg hi]
      cases he : e i <;> simp [Pair, Sign, bit, he]
  let s := fun i => bit e i + u i
  let t := fun i => u i - bit e i
  have hd : D s t = bit e := by funext i; unfold D s t; omega
  have hu : U s t = u := by funext i; unfold U s t; omega
  have hs : s k = 1 := by
    have h : ¬ ∃ j, p j = k := fun ⟨j,h⟩ => free j h
    simp only [s,u,dif_neg h]
    omega
  have merge : Sum.elim (bit e) (bit q) = bit x := by
    funext a
    cases a <;> rfl
  refine ⟨s,t,fun i => signed _ _ _ rfl (pair i),fun j => ?_⟩
  rw [hd,hu,hs,merge,Check,assigned]
  exact sub_add_cancel _ _

/-- A fixed substitution realizes precisely the projection to the
physical coordinates. Both residual endpoints may be virtual. -/
theorem projected_iff (defs : Defines A row) (hp : ∀ j, Sum.inl (p j) ∈ A j)
    (inj : Function.Injective p) (small : ∀ j, (A j).card ≤ 3)
    (k : I) (free : ∀ j, p j ≠ k) (e : I → Bool) :
    (∃ q : V → Bool, Valid A (Sum.elim e q)) ↔
      ∃ s t : I → ℤ, Encodes e s t ∧ Reduced A p row (D s t) (U s t) (s k) := by
  constructor
  · rintro ⟨q,ok⟩
    obtain ⟨s,t,enc,eq⟩ := realize hp inj small k free ok
    exact ⟨s,t,enc,(eliminate_iff defs p _ _ _).mp ⟨bit q,eq⟩⟩
  · rintro ⟨s,t,enc,eq⟩
    obtain ⟨z,hz⟩ := (eliminate_iff defs p _ _ _).mpr eq
    exact project hp enc (enc k).1 z hz

/-- Independence of the physical restrictions provides representatives
by Hall. Strictly fewer rows than physical sites leaves an anchor. -/
theorem sparse_projection [Fintype I] [Fintype J] {K : Type*} [Field K]
    (v : J → I → K) (ind : LinearIndependent K v)
    (support : ∀ j i, Sum.inl i ∉ A j → v j i = 0)
    (small : ∀ j, (A j).card ≤ 3) (defs : Defines A row)
    (room : Fintype.card J < Fintype.card I) :
    ∃ (p : J → I) (k : I), Function.Injective p ∧ (∀ j, Sum.inl (p j) ∈ A j) ∧
      (∀ j, p j ≠ k) ∧ ∀ e : I → Bool,
        (∃ q : V → Bool, Valid A (Sum.elim e q)) ↔
          ∃ s t : I → ℤ, Encodes e s t ∧ Reduced A p row (D s t) (U s t) (s k) := by
  let phys := fun j => univ.filter fun i => Sum.inl i ∈ A j
  obtain ⟨p,inj,hp⟩ := representatives v ind phys (fun j i h =>
    support j i (fun hi => h (mem_filter.mpr ⟨mem_univ _,hi⟩)))
  have hp' (j) : Sum.inl (p j) ∈ A j := (mem_filter.mp (hp j)).2
  have ns : ¬ Function.Surjective p := fun sur =>
    room.not_ge (Fintype.card_le_of_surjective p sur)
  obtain ⟨k,hk⟩ := not_forall.mp ns
  have free (j) : p j ≠ k := fun h => hk ⟨j,h⟩
  exact ⟨p,k,inj,hp',free,projected_iff defs hp' inj small k free⟩

assert_kernel_only TetraStereo.Combinatorics.ContactVirtual.eliminate_iff
assert_kernel_only TetraStereo.Combinatorics.ContactVirtual.project
assert_kernel_only TetraStereo.Combinatorics.ContactVirtual.realize
assert_kernel_only TetraStereo.Combinatorics.ContactVirtual.projected_iff
assert_kernel_only TetraStereo.Combinatorics.ContactVirtual.sparse_projection

end TetraStereo.Combinatorics.ContactVirtual
