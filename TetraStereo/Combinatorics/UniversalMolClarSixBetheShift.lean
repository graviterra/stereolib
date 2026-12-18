import TetraStereo.Combinatorics.UniversalMolClarSixBetheWronski

/-! # Every row of the shifted line is a nonzero physical product row
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {J : Type*} {x : ℝ}

def shiftedPoint (x : ℝ) := (x : ℂ) + I

theorem live (T : Finset ℕ) (x : ℝ) : (D T).eval (shiftedPoint x) ≠ 0 := by
  rw [D,eval_prod]
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun h => by simpa [shiftedPoint] using congrArg Complex.im h

theorem left_live (a : Dial) (x : ℝ) : a.local (shiftedPoint x) false ≠ 0 := by
  have r : a.r ≠ 0 := a.first.ne'
  have t : a.t ≠ 0 := a.scale.ne'
  simp [Dial.local,Curve.pair,live,r,t]

theorem gain_live (a : Dial) (x : ℝ) : multiplier a (shiftedPoint x) ≠ 0 := by
  have e : Selection.factor (ratio a (shiftedPoint x)) ≠ 0 := by
    intro m
    have u := Selection.square (ratio a (shiftedPoint x))
    rw [m,mul_zero] at u
    exact Selection.weight_ne _ u.symm
  exact div_ne_zero e (left_live a x)

theorem initial_shift (R : J → Dial) (x : ℝ) (i : J) (b : Bool) :
    initial R (shiftedPoint x) i b =
      multiplier (R i) (shiftedPoint x) * settings R (shiftedPoint x) i b := by
  cases b
  · simp [initial,basis,Selection.localRow,multiplier,settings,div_mul_cancel₀ _ (left_live _ _)]
  simp only [initial,basis,Selection.localRow,Bool.false_eq_true,if_false,if_true,multiplier,settings]
  rw [ratio]
  ring

variable [Fintype J]

theorem shift_amplitude (R : J → Dial) (x : ℝ) (v : Vector J) :
    response J v (initial R (shiftedPoint x)) =
      (∏ i, multiplier (R i) (shiftedPoint x)) * response J v (settings R (shiftedPoint x)) := by
  rw [response_at,response_at,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [initial_shift,prod_mul_distrib,mul_assoc]

theorem shift_iff (R : J → Dial) (x : ℝ) (v w : Vector J) :
    probability R (shiftedPoint x) v = probability R (shiftedPoint x) w ↔
      Complex.normSq (response J v (settings R (shiftedPoint x))) =
      Complex.normSq (response J w (settings R (shiftedPoint x))) := by
  have e : (∏ i, multiplier (R i) (shiftedPoint x)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => gain_live _ _
  rw [probability,probability,shift_amplitude,shift_amplitude,map_mul,map_mul]
  exact mul_right_inj' (Complex.normSq_eq_zero.not.mpr e)

assert_kernel_only shift_iff
end
end TetraStereo.Clar.Six.Bethe
