import TetraStereo.Gaussian.ShearGradedStage
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Graviterra — identity minimizes the finite scalar distance

For every finite depth and slot count, the identity shift gives a smallest
image among all scalar shifts. The stronger polynomial comparison bounds
the kernel by the kernel of the leading homogeneous term, including its
integer coefficient.
-/

noncomputable section
namespace Graviterra.Shear
open Polynomial

namespace Grading
variable {V : Type*} [AddCommGroup V] {h k d : ℕ} {G : Grading V h}
  {A B : AddMonoid.End V}

theorem Homogeneous.pow (ha : G.Homogeneous A 1) (k : ℕ) :
    G.Homogeneous (A^k) k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ _ => rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    rw [pow_succ']
    constructor
    · intro i x
      change G.pr (i+k+1) (A ((A^k) x)) = A ((A^k) (G.pr i x))
      rw [ha.up,ih.up]
    intro i hi x
    change G.pr i (A ((A^k) x)) = 0
    cases i with
    | zero => exact ha.low 0 (by decide) _
    | succ i => rw [ha.up, ih.low _ (Nat.lt_of_succ_lt_succ hi), map_zero]

theorem Homogeneous.coeff (ha : G.Homogeneous A k) (a : ℤ) :
    G.Homogeneous ((a : AddMonoid.End V) * A) k where
  up i x := by
    change G.pr (i+k) (a • A x) = a • A (G.pr i x)
    rw [map_zsmul, ha.up]
  low i hi x := by
    change G.pr i (a • A x) = 0
    rw [map_zsmul, ha.low _ hi, smul_zero]

theorem Homogeneous.lower (ha : G.Homogeneous A k) (hk : k < d) :
    G.Lower A d := by
  intro i x y he
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' (show k ≤ i+d by omega)
  rw [hj, ha.up, ha.up, he j (by omega)]

theorem Lower.add (ha : G.Lower A d) (hb : G.Lower B d) : G.Lower (A+B) d := by
  intro i x y h
  change G.pr (i+d) (A x + B x) = G.pr (i+d) (A y + B y)
  rw [map_add, map_add, ha _ _ _ h, hb _ _ _ h]

theorem Lower.sum (f : ℕ → AddMonoid.End V) (s : Finset ℕ)
    (hf : ∀ i ∈ s, G.Lower (f i) d) : G.Lower (∑ i ∈ s, f i) d := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ _ _ _ => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem leading [Finite V] (ha : G.Homogeneous A 1) (p : ℤ[X]) :
    null (aeval A p) ≤ null ((p.leadingCoeff : AddMonoid.End V) * A^p.natDegree) := by
  let f (i : ℕ) := (p.coeff i : AddMonoid.End V) * A^i
  have he : aeval A p = (p.leadingCoeff : AddMonoid.End V) * A^p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, f i := by
    have h := congrArg (aeval A) p.as_sum_range_C_mul_X_pow
    rw [Finset.sum_range_succ_comm] at h
    simp only [map_add, map_mul, aeval_C, map_pow, aeval_X, map_sum, coeff_natDegree] at h
    exact h
  rw [he]
  refine null_le ((ha.pow _).coeff _) (Lower.sum f _ ?_)
  intro i hi
  exact ((ha.pow i).coeff _).lower (Finset.mem_range.mp hi)

end Grading

theorem stage_leading (N m : ℕ) (p : ℤ[X]) :
    null (aeval (U N m) p) ≤
      null ((p.leadingCoeff : AddMonoid.End (Stage N m)) * (U N m - 1)^p.natDegree) := by
  obtain ⟨G,hg⟩ := Grading.graded_stage N m
  have h := Grading.leading hg (p.comp (X + C 1))
  rw [aeval_comp, map_add, aeval_X, aeval_C, map_one, sub_add_cancel,
    leadingCoeff_comp (by rw [natDegree_X_add_C]; decide : (X + C (1:ℤ)).natDegree ≠ 0),
    leadingCoeff_X_add_C, one_pow, mul_one, natDegree_comp, natDegree_X_add_C,
    mul_one] at h
  exact h

theorem identity_null_max (N m : ℕ) (a : ℤ) :
    null (U N m - (a : AddMonoid.End (Stage N m))) ≤ null (U N m - 1) := by
  have h := stage_leading N m (X - C a)
  rw [map_sub, aeval_X, aeval_C, leadingCoeff_X_sub_C, Int.cast_one,
    natDegree_X_sub_C, pow_one, one_mul] at h
  exact h

theorem identity_minimum (N m : ℕ) (a : ℤ) :
    Nat.card (U N m - 1).range ≤
      Nat.card (U N m - (a : AddMonoid.End (Stage N m))).range := by
  let B := U N m - (a : AddMonoid.End (Stage N m))
  apply Nat.le_of_mul_le_mul_right _ (null_pos B)
  refine (Nat.mul_le_mul_left _ (identity_null_max N m a)).trans_eq ?_
  rw [← Grading.card_map, ← Grading.card_map]

#print axioms stage_leading
#print axioms identity_null_max
#print axioms identity_minimum

end Graviterra.Shear
end
