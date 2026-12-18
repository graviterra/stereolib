import TetraStereo.Combinatorics.UniversalMolClarSixFrameMinor

/-! # Changing the basis of a polynomial plane
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q : ℂ[X]} {i j n : ℕ} {a : ℂ}

def adjust (P Q : ℂ[X]) (a : ℂ) (j : ℕ) :=
  C a * (C (Q.coeff j) * P - C (P.coeff j) * Q)

theorem adjust_coeff (P Q : ℂ[X]) (a : ℂ) (i j : ℕ) :
    (adjust P Q a j).coeff i = a * minor P Q i j := by
  simp only [adjust,coeff_C_mul,coeff_sub,minor]
  ring

theorem adjust_degree (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) :
    (adjust P Q a j).natDegree ≤ n := by
  unfold adjust
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (by simpa using p)) (natDegree_mul_le.trans (by simpa using q)))

theorem reflected_coeff (h : Reflect P) (i : ℕ) : conj (P.coeff i) = P.coeff i := by
  have e : mate P = P := by
    apply Polynomial.funext
    intro z
    rw [mate_eval,h,starRingEnd_self_apply]
  rw [←show (mate P).coeff i = conj (P.coeff i) by rw [mate,coeff_map],e]

theorem reflected_adjust (p : Reflect P) (q : Reflect Q) (b : conj a = a) :
    Reflect (adjust P Q a j) := by
  intro z
  simp only [adjust,eval_mul,eval_C,eval_sub,map_mul,map_sub,b,reflected_coeff p,
    reflected_coeff q,p z,q z]

theorem reflected_minor (p : Reflect P) (q : Reflect Q) (i j : ℕ) :
    conj (minor P Q i j) = minor P Q i j := by
  simp [minor,reflected_coeff p,reflected_coeff q]

theorem adjust_pins (e : minor P Q i j ≠ 0) :
    Pins (adjust P Q (minor P Q i j)⁻¹ j) (adjust Q P (minor P Q i j)⁻¹ i) i j := by
  have r : minor Q P j i = minor P Q i j := by simp [minor,mul_comm]
  constructor
  · rw [adjust_coeff,inv_mul_cancel₀ e]
  · rw [adjust_coeff,r,inv_mul_cancel₀ e]
  all_goals simp [adjust_coeff,minor,mul_comm]

theorem adjust_silent {S : Finset ℂ} (s : Silent P Q S) (a : ℂ) (i j : ℕ) :
    Silent (adjust P Q a j) (adjust Q P a i) S := by
  intro z h
  have e := s z h
  simp only [secant,adjust,eval_mul,eval_C,eval_sub] at e ⊢
  linear_combination a^2 * (P.coeff i * Q.coeff j - Q.coeff i * P.coeff j) * e

assert_kernel_only adjust_pins
assert_kernel_only adjust_silent
end
end TetraStereo.Clar.Six.Frame
