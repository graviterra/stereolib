import TetraStereo.Combinatorics.UniversalMolClarSixEightMinor

/-! # A normalized secant that extends to the real tangent
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q : ℂ[X]} {z : ℂ}

def row (x r a b c d e f : ℝ) := a + x*b + (x^2-r)*c + r*d + x*r*e + r^2*f

def test (P Q : ℂ[X]) (z : ℂ) :=
  row (2*z.re) (Complex.normSq z) (w P Q 0 1) (w P Q 0 2) (w P Q 0 3)
    (w P Q 1 2) (w P Q 1 3) (w P Q 2 3)

theorem cubic (p : P.natDegree ≤ 3) (z : ℂ) :
    P.eval z = P.coeff 0 + P.coeff 1*z + P.coeff 2*z^2 + P.coeff 3*z^3 := by
  rw [eval_eq_sum_range' (show P.natDegree < 4 from by omega)]
  norm_num [sum_range_succ]

set_option maxHeartbeats 600000 in
theorem identity (p : P.natDegree ≤ 3) (q : Q.natDegree ≤ 3)
    (t : Reflect P) (s : Reflect Q) (z : ℂ) :
    secant P Q z (conj z) = (conj z - z) * test P Q z := by
  simp only [secant,cubic p,cubic q,test,row,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_sub,w_cast t s,minor,←Complex.mul_conj]
  rw [show ((2 : ℝ) : ℂ) * (z.re : ℂ) = z + conj z by
    rw [Complex.add_conj,Complex.ofReal_mul]]
  ring

theorem test_zero (p : P.natDegree ≤ 3) (q : Q.natDegree ≤ 3)
    (t : Reflect P) (s : Reflect Q) (u : 0 < z.im)
    (e : secant P Q z (conj z) = 0) : test P Q z = 0 := by
  rw [identity p q t s] at e
  have n : conj z - z ≠ 0 := sub_ne_zero.mpr (Complex.conj_eq_iff_im.not.mpr u.ne')
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp e).resolve_left n)

assert_kernel_only test_zero
end
end TetraStereo.Clar.Six.Eight
