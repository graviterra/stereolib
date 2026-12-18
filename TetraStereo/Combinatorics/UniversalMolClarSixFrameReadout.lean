import TetraStereo.Combinatorics.UniversalMolClarSixFrameRetrieve

/-! # Normalized product probabilities at arbitrary nonreal parameters
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {J : Type*} {z : ℂ}

theorem nonreal_live (a : Dial) (u : 0 < z.im) : a.local z false ≠ 0 := by
  have t : (D a.knots).eval z ≠ 0 := by
    rw [D,eval_prod]
    refine prod_ne_zero_iff.mpr fun j _ => ?_
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr fun h => u.ne' (by rw [h,Complex.natCast_im])
  simp [Dial.local,Curve.pair,t,a.first.ne',a.scale.ne']

theorem gain (a : Dial) (h : 0 < z.im) : multiplier a z ≠ 0 := by
  have e : Selection.factor (ratio a z) ≠ 0 := by
    intro m
    have u := Selection.square (ratio a z)
    rw [m,mul_zero] at u
    exact Selection.weight_ne _ u.symm
  exact div_ne_zero e (nonreal_live a h)

theorem first (R : J → Dial) (h : 0 < z.im) (i : J) (b : Bool) :
    initial R z i b = multiplier (R i) z * settings R z i b := by
  cases b
  · simp [initial,basis,Selection.localRow,multiplier,settings,div_mul_cancel₀ _ (nonreal_live _ h)]
  simp only [initial,basis,Selection.localRow,Bool.false_eq_true,if_false,if_true,multiplier,settings]
  rw [ratio]
  ring

variable [Fintype J]

theorem amplitude (R : J → Dial) (h : 0 < z.im) (x : Vector J) :
    response J x (initial R z) = (∏ i, multiplier (R i) z) * response J x (settings R z) := by
  rw [response_at,response_at,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [first R h,prod_mul_distrib,mul_assoc]

theorem nonreal_prob (R : J → Dial) (h : 0 < z.im) {x y : Vector J}
    (u : probability R z x = probability R z y) :
    Complex.normSq (response J x (settings R z)) =
    Complex.normSq (response J y (settings R z)) := by
  have e : (∏ i, multiplier (R i) z) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => gain _ h
  rw [probability,probability,amplitude R h,amplitude R h,map_mul,map_mul] at u
  exact mul_left_cancel₀ (Complex.normSq_eq_zero.not.mpr e) u

assert_kernel_only nonreal_prob
end
end TetraStereo.Clar.Six.Frame
