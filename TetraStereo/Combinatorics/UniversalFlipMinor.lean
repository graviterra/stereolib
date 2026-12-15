import TetraStereo.KernelOnly
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three scalar tests for the anchored Gram matrix

A division-free completion of squares proves the three-dimensional
case of Sylvester's criterion. In particular the determinant alone
is never used to test an arbitrary corner of a distance box.
-/

namespace TetraStereo.Combinatorics.Universal.Flip
open Matrix
noncomputable section

private theorem reflEntry {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A.IsHermitian)
    (i j : Fin 3) : A j i = A i j := by simpa using h.apply i j

private theorem squares (A : Matrix (Fin 3) (Fin 3) ℝ) (h : A.IsHermitian)
    (x : Fin 3 → ℝ) :
    let a := A 0 0
    let b := a * A 1 1 - A 0 1 ^ 2
    a * b * (star x ⬝ᵥ (A *ᵥ x)) =
      b * (a * x 0 + A 0 1 * x 1 + A 0 2 * x 2)^2 +
      (b * x 1 + (a * A 1 2 - A 0 1 * A 0 2) * x 2)^2 +
      a * A.det * x 2 ^ 2 := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.det_fin_three,
    reflEntry h 0 1,reflEntry h 0 2,reflEntry h 1 2]
  ring

theorem pos_iff (A : Matrix (Fin 3) (Fin 3) ℝ) (h : A.IsHermitian) :
    A.PosDef ↔ 0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 ∧ 0 < A.det := by
  constructor
  · intro hp
    have a : 0 < A 0 0 := hp.diag_pos
    refine ⟨a,?_,hp.det_pos⟩
    have ne : ![-A 0 1,A 0 0,(0:ℝ)] ≠ (0 : Fin 3 → ℝ) :=
      fun e => a.ne' (congrFun e 1)
    have q := hp.dotProduct_mulVec_pos ne
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,reflEntry h 0 1] at q
    apply pos_of_mul_pos_right _ a.le
    linarith only [q]
  rintro ⟨a,b,d⟩
  refine PosDef.of_dotProduct_mulVec_pos h ?_
  intro x hx
  apply pos_of_mul_pos_right _ (mul_pos a b).le
  rw [squares A h x]
  by_cases z : x 2 = 0
  · simp only [z,mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    by_cases y : x 1 = 0
    · have xx : x 0 ≠ 0 := by
        intro h0
        exact hx (by funext i; fin_cases i <;> assumption)
      simp only [y,mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      exact mul_pos b (sq_pos_of_ne_zero (mul_ne_zero a.ne' xx))
    exact add_pos_of_nonneg_of_pos (mul_nonneg b.le (sq_nonneg _))
      (sq_pos_of_ne_zero (mul_ne_zero b.ne' y))
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg b.le (sq_nonneg _)) (sq_nonneg _))
    (mul_pos (mul_pos a d) (sq_pos_of_ne_zero z))

assert_kernel_only pos_iff
end
end TetraStereo.Combinatorics.Universal.Flip
