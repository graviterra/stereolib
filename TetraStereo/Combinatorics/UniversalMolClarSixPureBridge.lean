import TetraStereo.Combinatorics.UniversalMolClarSixPurePaths

/-! # A certificate that rules out two shortest discrepancies

A crossing at two variable right sites puts an endpoint of
one pair strictly closer to both endpoints of the other.
The test handles every orientation of the two edge unions.
-/
namespace TetraStereo.Clar.Six.Pure
open Finset Matching
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {p q u v : Drawing E} {a b c d : I → I}

structure Route (I : Type*) where
  swap₁ : Bool
  swap₂ : Bool
  i : I
  j : I
  first : List I
  second : List I

def Bridge (p q u v : Drawing E) :=
  distance p q = distance u v ∧
  ∃ t, (t = u ∨ t = v) ∧ distance p t < distance p q ∧ distance q t < distance p q

def inspect (a b c d : I → I) (r : Route I) := decide (
  (∀ x, (a x = b x ↔ c x = d x) ∧ (a x = b x → a x = c x)) ∧
  a r.i ≠ b r.i ∧ a r.j ≠ b r.j ∧ a r.i = c r.i ∧ b r.j = c r.j ∧
  chain a b r.i r.j r.first = true ∧ chain c d r.i r.j r.second = true)

theorem bridge (h : SamePair p.val q.val a b) (k : SamePair u.val v.val c d)
    {r : Route I} (l : inspect a b c d r = true) : Bridge p q u v := by
  obtain ⟨fixed,si,sj,x,y,f,g⟩ := of_decide_eq_true l
  have sets : active a b = active c d := by
    ext i
    simp [active,(fixed i).1]
  obtain ⟨t,θ,ti,tj⟩ := endpoint k g
  refine ⟨by rw [distance,distance,active_same h,active_same k,sets],t,θ,?_⟩
  have tv {i : I} (e : a i = b i) : t.val i = a i := by
    have w := k.fixed ((fixed i).1.mp e)
    rcases θ with rfl|rfl
    · exact w.1.trans ((fixed i).2 e).symm
    exact w.2.trans ((fixed i).2 e).symm
  have cut {m n : Drawing E} (j : SamePair m.val n.val a b) :
      active m.val t.val ⊂ active a b := by
    constructor
    · intro i mem
      refine mem_filter.mpr ⟨mem_univ i,fun e => ?_⟩
      exact (mem_filter.mp mem).2 ((j.fixed e).1.trans (tv e).symm)
    intro sub
    rcases intersects j f sj (ti.trans x.symm) (tj.trans y.symm) with eq|eq
    · exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,si⟩))).2 eq
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,sj⟩))).2 eq
  simp only [distance,active_same h]
  exact ⟨card_lt_card (cut h),card_lt_card (cut h.reverse)⟩

def check (a b c d : I → I) (r : Route I) :=
  inspect (if r.swap₁ then b else a) (if r.swap₁ then a else b)
    (if r.swap₂ then d else c) (if r.swap₂ then c else d) r

theorem check_ok (h : SamePair p.val q.val a b) (k : SamePair u.val v.val c d)
    {r : Route I} (l : check a b c d r = true) : Bridge p q u v := by
  unfold check at l
  split_ifs at l
  · exact bridge h.flip k.flip l
  · exact bridge h.flip k l
  · exact bridge h k.flip l
  exact bridge h k l

variable {r : ℕ} {α : Coeff E} {β : Fin r → Coeff E}

theorem Bridge.impossible (h : Balanced α β) (w : Bridge p q u v)
    (l : gap α β p q ≠ 0) (n : gap α β u v ≠ 0)
    (e : ∀ x y, distance x y < distance p q → gap α β x y = 0) : False := by
  obtain ⟨_,t,o,f,g⟩ := w
  apply l
  apply h.trans _ (e _ _ f) (e _ _ g)
  rcases o with rfl|rfl
  · exact h.source n
  exact h.target n

theorem impossible (h : Balanced α β) (s : Shortest α β p q) (n : gap α β u v ≠ 0)
    (w : Bridge p q u v ∨ Bridge u v p q) : False := by
  rcases w with w|w
  · exact w.impossible h s.bad n s.near
  exact w.impossible h n s.bad (by rw [w.1];exact s.near)

assert_kernel_only check_ok
assert_kernel_only impossible
end
end TetraStereo.Clar.Six.Pure
