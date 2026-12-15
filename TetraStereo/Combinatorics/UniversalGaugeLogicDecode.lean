import TetraStereo.Combinatorics.UniversalGaugeLogic

/-!
# Correctness of the two-row decoder

Along an implication the reachable row can only shrink. Its complement's
row can only grow, by duality. Thus a strict lexicographic preference
for a literal over its complement propagates along every implication.
The lookup order need only distinguish each complementary pair.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge

open Relation

variable {I J : Type} {E : Lit I → Lit I → Prop} {R : Lit I → Lit I → Bool}
  {ls : List (Lit I)} {u v : Lit I}

private def digit (a b tail : Bool) : Bool := if a = b then tail else b

private theorem digit_mono : ∀ a b c d s t : Bool, (c = true → a = true) →
    (b = true → d = true) → (s = true → t = true) →
    digit a b s = true → digit c d t = true := by decide +kernel

private theorem row_cons (a b : J → Bool) (j : J) (js : List J) :
    (rowMeter a b (j::js)).1 = digit (a j) (b j) (rowMeter a b js).1 := by
  rw [rowMeter,digit]
  split <;> rfl

theorem row_mono {a b c d : J → Bool} (ac : ∀ j, c j = true → a j = true)
    (bd : ∀ j, b j = true → d j = true) (js : List J) :
    (rowMeter a b js).1 = true → (rowMeter c d js).1 = true := by
  induction js with
  | nil => exact id
  | cons j js ih =>
    rw [row_cons,row_cons]
    exact digit_mono _ _ _ _ _ _ (ac j) (bd j) ih

theorem row_swap {a b : J → Bool} {js : List J} (diff : ∃ j ∈ js, a j ≠ b j) :
    (rowMeter b a js).1 = !(rowMeter a b js).1 := by
  induction js with
  | nil => simp at diff
  | cons j js ih =>
    rw [row_cons,row_cons]
    by_cases eq : a j = b j
    · obtain ⟨k,mem,ne⟩ := diff
      have ktail : k ∈ js := (List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction)
      simpa only [digit,eq,if_true] using ih ⟨k,ktail,ne⟩
    cases ha : a j <;> cases hb : b j <;> simp_all [digit]

def Distinguishes (R : Lit I → Lit I → Bool) (ls : List (Lit I)) :=
  ∀ u, ∃ j ∈ ls, R u j ≠ R (opp u) j

/-- Full coverage suffices because the diagonal of the closure is true. -/
theorem distinguish (ok : Exact E R) (cover : ∀ u, u ∈ ls) (clean : Clear E) :
    Distinguishes R ls := by
  intro u
  by_cases eq : R u u = R (opp u) u
  · refine ⟨opp u,cover _,?_⟩
    intro other
    apply clean u
    exact ⟨(ok _ _).mp (other.trans ((ok _ _).mpr ReflTransGen.refl)),
      (ok _ _).mp (eq.symm.trans ((ok _ _).mpr ReflTransGen.refl))⟩
  exact ⟨u,cover _,eq⟩

theorem decode_iff (sep : Distinguishes R ls) (u : Lit I) :
    Chosen (decode R ls) u ↔ (rowMeter (R u) (R (opp u)) ls).1 = true := by
  rcases u with ⟨i,_|_⟩
  · change Chosen (decode R ls) (opp (i,true)) ↔
      (rowMeter (R (opp (i,true))) (R (i,true)) ls).1 = true
    rw [chosen_opp,row_swap (sep (i,true))]
    change ¬ (decode R ls i = true) ↔ (!decode R ls i) = true
    cases decode R ls i <;> simp
  rfl

/-- Only the monotonicity of the rows along edges and separation on
complements are needed. In particular the columns may be a subset. -/
theorem decode_of_rows (dual : Dual E)
    (down : ∀ u v, E u v → ∀ j, R v j = true → R u j = true)
    (sep : Distinguishes R ls) : Models E (decode R ls) := by
  intro u v edge chosen
  rw [decode_iff sep] at chosen ⊢
  exact row_mono (down _ _ edge) (down _ _ (dual _ _ edge)) ls chosen

theorem decode_models (dual : Dual E) (ok : Exact E R) (cover : ∀ u, u ∈ ls) (clean : Clear E) :
    Models E (decode R ls) := by
  apply decode_of_rows dual _ (distinguish ok cover clean)
  intro u v edge j h
  exact (ok _ _).mpr (.head edge ((ok _ _).mp h))

theorem decode_correct (dual : Dual E) (ok : Exact E R) (cover : ∀ u, u ∈ ls) :
    Models E (decode R ls) ↔ ∃ x, Models E x :=
  ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => decode_models dual ok cover h.clear⟩

assert_kernel_only row_mono
assert_kernel_only row_swap
assert_kernel_only distinguish
assert_kernel_only decode_iff
assert_kernel_only decode_of_rows
assert_kernel_only decode_models
assert_kernel_only decode_correct
end TetraStereo.Combinatorics.UniversalStereo.Gauge
