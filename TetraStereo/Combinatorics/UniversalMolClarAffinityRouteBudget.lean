import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteFixed

/-! # One batch pays for all its new partial moments -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F G : Site → Z → Bra} {h : List Mask} {A B T : Mask}

theorem masked_grow (f : ∀ i, Frame (F i)) (pad : Z) (y)
    (a : A ⊆ T) (b : T ⊆ B) :
    (∑ z ∈ Batch.segment pad (labels A) y, masked T F z) ≤
      ∑ z ∈ Batch.segment pad (labels A) y, masked B F z := by
  let r : Batch.Plan Site Z := ⟨pad,labels A,F,fun _ => F⟩
  have c (i) (e : i ∉ T) :
      ∀ z t, Function.update z i t ∈ Batch.segment pad (labels A) y ↔
        z ∈ Batch.segment pad (labels A) y := by
    apply r.closed
    intro h
    exact e (a ((labels_mem _ _).mp ((r.mem_mask i).mp h)))
  simpa only [union_eq_left.mpr b] using enlarge f c B

theorem charge_budget (f : ∀ i, Frame (F i)) (pad : Z) (y) (A B : Mask) :
    (∑ z ∈ Batch.segment pad (labels A) y, prior F z * charge A B (viewRay F z)) ≤
      count * ∑ z ∈ Batch.segment pad (labels A) y, masked B F z := by
  let E := Batch.segment pad (labels A) y
  let g (T) (z) := if A ⊆ T ∧ T ⊆ B then masked T F z else 0
  have d (z) : prior F z * charge A B (viewRay F z) = ∑ T, g T z := by
    simp only [g,charge,masked,mul_sum,mul_ite,mul_zero]
  have bound (T) : ∑ z ∈ E, g T z ≤ ∑ z ∈ E, masked B F z := by
    by_cases e : A ⊆ T ∧ T ⊆ B
    · simpa only [g,e] using masked_grow f pad y e.1 e.2
    simp only [g,e,if_false,sum_const_zero]
    exact sum_nonneg fun _ _ => mul_nonneg (prior_ge _ _) (abs_nonneg _)
  simp_rw [d]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) fun T _ => bound T).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul,count,E]

theorem advance_fixed (f : ∀ i, Frame (F i)) (pad : Z) (y : Site → Z) (a : curr h ⊆ B) :
    (∑ z ∈ Batch.segment pad (labels (curr h)) y, potential (B::h) F z) ≤ score pad h F y := by
  have d := charge_budget f pad y (curr h) B
  have t := masked_grow f pad y (Subset.refl _) a
  have p := mul_le_mul_of_nonneg_left t
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) h.length) count_pos.le)
  have w : curr (B::h) = B := rfl
  simp only [score,potential,saved,w,List.length_cons,Nat.cast_add,Nat.cast_one,
    mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left d exchange_pos.le,
    mul_le_mul_of_nonneg_left p exchange_pos.le]

assert_kernel_only charge_budget
assert_kernel_only advance_fixed

end
end TetraStereo.Clar.Affinity.Route
