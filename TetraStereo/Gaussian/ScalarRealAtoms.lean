import TetraStereo.Gaussian.RealDegree

/-!
# Graviterra — a share and its reciprocal degree

A component of weight a contributes a unit-cost trajectory with
reward a·q. Its measure has mass a at 1/a. A zero share contributes
the zero measure, including at the point 0.
-/

noncomputable section
namespace Graviterra.RealDegree

open MeasureTheory Set Function
open scoped ENNReal
variable {a b : ℝ}

def componentLaw (a : ℝ) : Measure ℝ := ENNReal.ofReal a • Measure.dirac (1/a)

theorem share_univ (a : ℝ) : componentLaw a univ = ENNReal.ofReal a := by
  simp [componentLaw]

theorem share_support (h : a ≤ 1) : componentLaw a (Iio 1) = 0 := by
  rcases le_or_gt a 0 with e|e
  · simp [componentLaw,ENNReal.ofReal_of_nonpos e]
  have f : 1 ≤ 1/a := (le_div_iff₀ e).mpr (by simpa using h)
  simp [componentLaw]
  exact Or.inr (by simpa using f)

theorem share_integral (h : 0 ≤ a) (x : ℝ) :
    transform (componentLaw a) x = max (x*a-1) 0 := by
  rw [transform,componentLaw,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal h,smul_eq_mul]
  rcases h.eq_or_lt with rfl|h
  · norm_num
  rw [hinge,mul_max_of_nonneg _ _ h.le,mul_zero,mul_sub,mul_one_div_cancel h.ne',mul_comm]

theorem share_finite (a : ℝ) : IsFiniteMeasure (componentLaw a) :=
  ⟨(share_univ a).trans_lt ENNReal.ofReal_lt_top⟩

theorem pair (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    Represents (componentLaw a + componentLaw b) (fun x => max (x*a-1) 0 + max (x*b-1) 0) := by
  have i := share_support (show a ≤ 1 by linarith)
  have j := share_support (show b ≤ 1 by linarith)
  refine ⟨by rw [Measure.add_apply,i,j,zero_add],?_,?_⟩
  · rw [Measure.add_apply,share_univ,share_univ,← ENNReal.ofReal_add ha hb]
    exact ENNReal.ofReal_le_one.mpr hab
  intro x
  letI := share_finite a
  letI := share_finite b
  change max (x*a-1) 0 + max (x*b-1) 0 = transform (componentLaw a + componentLaw b) x
  rw [transform,integral_add_measure (integrable i x) (integrable j x)]
  exact congrArg₂ (· + ·) (share_integral ha x).symm (share_integral hb x).symm

theorem pair_missing (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - (componentLaw a + componentLaw b).real univ = 1-a-b := by
  rw [measureReal_def,Measure.add_apply,share_univ,share_univ,← ENNReal.ofReal_add ha hb,
    ENNReal.toReal_ofReal (add_nonneg ha hb),sub_add_eq_sub_sub]

#print axioms share_univ
#print axioms share_support
#print axioms share_integral
#print axioms pair
#print axioms pair_missing

end Graviterra.RealDegree
end
