import TetraStereo.Combinatorics.UniversalMolClarSixCurveQubits

/-! # Normalized local bases along the product curve
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Selection
variable {J : Type*} {z : ℂ}

def ratio (a : Dial) (z : ℂ) := a.local z true / a.local z false

def basis (R : J → Dial) (z : ℂ) (u : Word J) : Rows J :=
  fun i b => factor (ratio (R i) z) * localRow (ratio (R i) z) (u i) b

def initial (R : J → Dial) (z : ℂ) : Rows J := basis R z (fun _ => false)

theorem basis_local (R : J → Dial) (z : ℂ) (u : Word J) (i : J) :
    basis R z u i = basis R z (fun _ => u i) i := rfl

theorem basis_orthogonal (R : J → Dial) (z : ℂ) (i : J) (a b : Bool) :
    ∑ t, conj (basis R z (fun _ => a) i t) * basis R z (fun _ => b) i t =
      if a = b then 1 else 0 := orthogonal _ a b

theorem ratio_real (a : Dial) (x : ℝ) : conj (ratio a x) = ratio a x := by
  simp only [ratio,map_div₀,Dial.real]

theorem basis_real (R : J → Dial) (x : ℝ) (u : Word J) (i : J) (b : Bool) :
    conj (basis R x u i b) = basis R x u i b := by
  cases b <;> cases m : u i <;> simp [basis,m,localRow,factor,ratio_real]

def multiplier (a : Dial) (z : ℂ) := factor (ratio a z) / a.local z false

theorem multiplier_ne (a : Dial) (h : z.re < 0) : multiplier a z ≠ 0 := by
  have e : factor (ratio a z) ≠ 0 := by
    intro m
    have u := Selection.square (ratio a z)
    rw [m,mul_zero] at u
    exact Selection.weight_ne _ u.symm
  exact div_ne_zero e (a.live h)

theorem initial_at (R : J → Dial) (h : z.re < 0) (i : J) (b : Bool) :
    initial R z i b = multiplier (R i) z * settings R z i b := by
  cases b
  · simp [initial,basis,localRow,multiplier,settings,div_mul_cancel₀ _ ((R i).live h)]
  simp only [initial,basis,localRow,Bool.false_eq_true,if_false,if_true,multiplier,settings]
  rw [ratio]
  ring

variable [Fintype J]

def probability (R : J → Dial) (z : ℂ) (x : Vector J) :=
  Complex.normSq (response J x (initial R z))

theorem first_amplitude (R : J → Dial) (h : z.re < 0) (x : Vector J) :
    response J x (initial R z) = (∏ i, multiplier (R i) z) * response J x (settings R z) := by
  rw [response_at,response_at,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [initial_at R h,prod_mul_distrib,mul_assoc]

theorem probability_eq (R : J → Dial) (h : z.re < 0) {x y : Vector J}
    (t : probability R z x = probability R z y) :
    Complex.normSq (response J x (settings R z)) =
      Complex.normSq (response J y (settings R z)) := by
  have m : (∏ i, multiplier (R i) z) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => multiplier_ne _ h
  rw [probability,probability,first_amplitude R h,first_amplitude R h,map_mul,map_mul] at t
  exact mul_left_cancel₀ (Complex.normSq_eq_zero.not.mpr m) t

assert_kernel_only basis_orthogonal
assert_kernel_only basis_real
assert_kernel_only probability_eq
end
end TetraStereo.Clar.Six.Curve
