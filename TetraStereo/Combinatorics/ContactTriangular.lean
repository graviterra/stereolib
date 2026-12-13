import TetraStereo.Combinatorics.ContactVirtual

/-! # Eliminating virtual sites in triangular order

Give every virtual site a natural-number level. Its defining check
may reference any virtual sites of lower level. Starting with zeroes,
simultaneously substitute each defining equation for one round per
level. Each coordinate stabilizes after its own level plus one rounds,
and the resulting integer values uniquely satisfy the defining rows.
The remaining equations involve only physical signs.
-/

namespace TetraStereo.Combinatorics.ContactTriangular

open Finset ContactXor
open ContactVirtual (rest Check project realize)

variable {I V J : Type*} [DecidableEq I] [DecidableEq V]
  {A : J → Finset (I ⊕ V)} {p : J → I} {row : V → J} {level : V → ℕ}

def Triangular (A : J → Finset (I ⊕ V)) (row : V → J) (level : V → ℕ) : Prop :=
  ∀ v, Sum.inr v ∈ A (row v) ∧
    ∀ w, Sum.inr w ∈ A (row v) → w ≠ v → level w < level v

def update (A : J → Finset (I ⊕ V)) (p : J → I) (row : V → J)
    (d u : I → ℤ) (g : ℤ) (z : V → ℤ) (v : V) : ℤ :=
  g - u (p (row v)) -
    ∑ a ∈ (rest A p (row v)).erase (Sum.inr v), Sum.elim d z a

def rounds (A : J → Finset (I ⊕ V)) (p : J → I) (row : V → J)
    (d u : I → ℤ) (g : ℤ) : ℕ → V → ℤ
  | 0 => fun _ => 0
  | n+1 => update A p row d u g (rounds A p row d u g n)

def solve (A : J → Finset (I ⊕ V)) (p : J → I) (row : V → J) (level : V → ℕ)
    (d u : I → ℤ) (g : ℤ) (v : V) :=
  rounds A p row d u g (level v + 1) v

def Reduced (A : J → Finset (I ⊕ V)) (p : J → I) (row : V → J) (level : V → ℕ)
    (d u : I → ℤ) (g : ℤ) : Prop :=
  ∀ j, j ∉ Set.range row →
    Check A p (Sum.elim d (solve A p row level d u g)) u g j

private theorem defining (tri : Triangular A row level) (d u : I → ℤ) (z : V → ℤ)
    (g : ℤ) (v : V) :
    Check A p (Sum.elim d z) u g (row v) ↔ z v = update A p row d u g z v := by
  have mem : Sum.inr v ∈ rest A p (row v) :=
    mem_erase.mpr ⟨by simp,(tri v).1⟩
  rw [Check, ← sum_erase_add _ _ mem, Sum.elim_inr, update]
  omega

private theorem update_eq (tri : Triangular A row level) (p : J → I) (d u : I → ℤ)
    (g : ℤ) (v : V) {z y : V → ℤ} (agree : ∀ w, level w < level v → z w = y w) :
    update A p row d u g z v = update A p row d u g y v := by
  unfold update
  congr 1
  apply sum_congr rfl
  intro a ha
  cases a with
  | inl => rfl
  | inr w =>
    obtain ⟨ne,h⟩ := mem_erase.mp ha
    exact agree w ((tri v).2 w (mem_erase.mp h).2 (fun eq => ne (congrArg Sum.inr eq)))

/-- Two substitution depths give the same result as soon as both
depths exceed the level of the requested site. -/
theorem stable (tri : Triangular A row level) (p : J → I) (d u : I → ℤ)
    (g : ℤ) (v : V) (n m : ℕ) (hn : level v < n) (hm : level v < m) :
    rounds A p row d u g n v = rounds A p row d u g m v := by
  induction n generalizing v m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [rounds,rounds]
      apply update_eq tri
      exact fun w hw => ih w m (by omega) (by omega)

/-- The explicit triangular substitution is the unique integer solution
of all designated rows for any physical inputs and anchor. -/
theorem solution_iff (tri : Triangular A row level) (p : J → I) (d u : I → ℤ)
    (g : ℤ) (z : V → ℤ) :
    (∀ v, Check A p (Sum.elim d z) u g (row v)) ↔ z = solve A p row level d u g := by
  constructor
  · intro eq
    have enough (n : ℕ) (v : V) (hn : level v < n) : z v = rounds A p row d u g n v := by
      induction n generalizing v with
      | zero => omega
      | succ n ih =>
        rw [(defining tri d u z g v).mp (eq v),rounds]
        apply update_eq tri
        exact fun w hw => ih w (by omega)
    exact funext fun v => enough (level v + 1) v (Nat.lt_succ_self _)
  · rintro rfl v
    apply (defining tri d u _ g v).mpr
    change rounds A p row d u g (level v + 1) v = _
    rw [rounds]
    apply update_eq tri
    exact fun w hw => stable tri p d u g w _ (level w + 1) hw (Nat.lt_succ_self _)

/-- Deleting all defining rows after substitution preserves feasibility. -/
theorem eliminate_iff (tri : Triangular A row level) (p : J → I) (d u : I → ℤ) (g : ℤ) :
    (∃ z : V → ℤ, ∀ j, Check A p (Sum.elim d z) u g j) ↔ Reduced A p row level d u g := by
  constructor
  · rintro ⟨z,h⟩
    have eq := (solution_iff tri p d u g z).mp (fun v => h (row v))
    subst z
    exact fun j _ => h j
  · intro h
    refine ⟨solve A p row level d u g,fun j => ?_⟩
    by_cases hj : j ∈ Set.range row
    · obtain ⟨v,rfl⟩ := hj
      exact (solution_iff tri p d u g _).mpr rfl v
    · exact h j hj

/-- The equations left on physical signs give exactly the words with
a binary completion. No boundedness of virtual integers is needed. -/
theorem projected_iff (tri : Triangular A row level) (hp : ∀ j, Sum.inl (p j) ∈ A j)
    (inj : Function.Injective p) (small : ∀ j, (A j).card ≤ 3)
    (k : I) (free : ∀ j, p j ≠ k) (e : I → Bool) :
    (∃ q : V → Bool, ContactVirtual.Valid A (Sum.elim e q)) ↔
      ∃ s t : I → ℤ, Encodes e s t ∧ Reduced A p row level (D s t) (U s t) (s k) := by
  constructor
  · rintro ⟨q,ok⟩
    obtain ⟨s,t,enc,eq⟩ := realize hp inj small k free ok
    exact ⟨s,t,enc,(eliminate_iff tri p _ _ _).mp ⟨bit q,eq⟩⟩
  · rintro ⟨s,t,enc,eq⟩
    obtain ⟨z,hz⟩ := (eliminate_iff tri p _ _ _).mpr eq
    exact project hp enc (enc k).1 z hz

omit [DecidableEq I] in
/-- In the two-stage case only the seed may occur in the definition
of a different virtual site. Its own row must contain no other virtual. -/
theorem two_stages (seed : V) (own : ∀ v, Sum.inr v ∈ A (row v))
    (only : ∀ v w, Sum.inr w ∈ A (row v) → w ≠ v → w = seed) :
    Triangular A row (fun v => if v = seed then 0 else 1) := by
  refine fun v => ⟨own v, fun w h ne => ?_⟩
  have hw := only v w h ne
  have hv : v ≠ seed := fun eq => ne (hw.trans eq.symm)
  simp [hw,hv]

/-- Independence of the physical restrictions provides representatives
by Hall. Strictly fewer rows than physical sites leaves an anchor. -/
theorem sparse_projection [Fintype I] [Fintype J] {K : Type*} [Field K]
    (v : J → I → K) (ind : LinearIndependent K v)
    (support : ∀ j i, Sum.inl i ∉ A j → v j i = 0)
    (small : ∀ j, (A j).card ≤ 3) (tri : Triangular A row level)
    (room : Fintype.card J < Fintype.card I) :
    ∃ (p : J → I) (k : I), Function.Injective p ∧ (∀ j, Sum.inl (p j) ∈ A j) ∧
      (∀ j, p j ≠ k) ∧ ∀ e : I → Bool,
        (∃ q : V → Bool, ContactVirtual.Valid A (Sum.elim e q)) ↔
          ∃ s t : I → ℤ, Encodes e s t ∧ Reduced A p row level (D s t) (U s t) (s k) := by
  let phys := fun j => univ.filter fun i => Sum.inl i ∈ A j
  obtain ⟨p,inj,hp⟩ := representatives v ind phys (fun j i h =>
    support j i (fun hi => h (mem_filter.mpr ⟨mem_univ _,hi⟩)))
  have hp' (j) : Sum.inl (p j) ∈ A j := (mem_filter.mp (hp j)).2
  have ns : ¬ Function.Surjective p := fun sur =>
    room.not_ge (Fintype.card_le_of_surjective p sur)
  obtain ⟨k,hk⟩ := not_forall.mp ns
  have free (j) : p j ≠ k := fun h => hk ⟨j,h⟩
  exact ⟨p,k,inj,hp',free,projected_iff tri hp' inj small k free⟩

assert_kernel_only TetraStereo.Combinatorics.ContactTriangular.stable
assert_kernel_only TetraStereo.Combinatorics.ContactTriangular.solution_iff
assert_kernel_only TetraStereo.Combinatorics.ContactTriangular.eliminate_iff
assert_kernel_only TetraStereo.Combinatorics.ContactTriangular.projected_iff
assert_kernel_only TetraStereo.Combinatorics.ContactTriangular.two_stages
assert_kernel_only TetraStereo.Combinatorics.ContactTriangular.sparse_projection

end TetraStereo.Combinatorics.ContactTriangular
