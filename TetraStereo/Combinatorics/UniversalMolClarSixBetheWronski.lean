import TetraStereo.Combinatorics.UniversalMolClarSixBetheInterpolate

/-! # Real discrete Wronskians with arbitrary prescribed real roots
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {a : ℕ}

def wronskian (P Q : ℂ[X]) (z : ℂ) :=
  P.eval (z+I) * Q.eval (z-I) - P.eval (z-I) * Q.eval (z+I)

def companion (y b : Fin a → ℝ) (c : ℝ) := C (c : ℂ) * X * full y - combine b (part y)

theorem companion_real (y b : Fin a → ℝ) (c : ℝ) : Reflect (companion y b c) :=
  (((reflect_const c).mul (show Reflect X by intro z; simp)).mul
    (reflect_full y)).sub (reflect_combine b (reflect_part y))

theorem companion_degree (y b : Fin a → ℝ) (c : ℝ) :
    (companion y b c).natDegree ≤ a+1 := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
    ((combine_degree b (part_degree y)).trans (Nat.le_succ _)))
  have h := natDegree_mul_le (p := C (c : ℂ)) (q := X)
  rw [natDegree_C,natDegree_X] at h
  have e := full_degree y
  omega

theorem part_formula (y b : Fin a → ℝ) (z : ℂ) :
    wronskian (combine b (part y)) (full y) z = -(2*I) * (terms y b).eval z := by
  rw [wronskian,combine_eval,combine_eval,terms,combine_eval,sum_mul,sum_mul,
    ←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [doublet_eval,factor y i (z-I),factor y i (z+I)]
  ring

theorem companion_formula (y b : Fin a → ℝ) (c : ℝ) (z : ℂ) :
    wronskian (companion y b c) (full y) z =
      2*I * ((C (c : ℂ) * doublet (full y)).eval z + (terms y b).eval z) := by
  have h := part_formula y b z
  rw [wronskian] at h
  simp only [wronskian,companion,eval_sub,eval_mul,eval_X,eval_C,doublet_eval]
  linear_combination -h

/-- An existence result, with all multiplicities allowed. -/
theorem inverse_wronski (t : Fin (2*a) → ℝ) :
    ∃ P Q : ℂ[X], Reflect P ∧ Reflect Q ∧ P.natDegree ≤ a+1 ∧ Q.natDegree ≤ a ∧
      ∀ z, wronskian P Q z = 2*I * (full t).eval z := by
  obtain ⟨y,b,c,h⟩ := reconstruction t
  refine ⟨companion y b c,full y,companion_real _ _ _,reflect_full _,
    companion_degree _ _ _,full_degree _,fun z => ?_⟩
  rw [companion_formula,←h,eval_sub,sub_add_cancel]

assert_kernel_only inverse_wronski
end
end TetraStereo.Clar.Six.Bethe
