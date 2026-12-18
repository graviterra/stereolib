import TetraStereo.Combinatorics.UniversalMolClarSixFrameOdd

/-! # Modulus equality, coefficient conjugation and secants
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {P Q H : ℂ[X]} {z : ℂ} {S : Finset ℂ}

theorem mate_twice (P : ℂ[X]) : mate (mate P) = P := by
  apply Polynomial.funext
  intro z
  rw [mate_eval,mate_eval,starRingEnd_self_apply,starRingEnd_self_apply]

theorem mate_live (p : P ≠ 0) : mate P ≠ 0 := by
  intro e
  exact p (by rw [←mate_twice P,e,mate,Polynomial.map_zero])

theorem mate_deg (P : ℂ[X]) : (mate P).natDegree = P.natDegree := by
  have u := mate_degree (mate P)
  rw [mate_twice] at u
  exact (mate_degree P).antisymm u

theorem axis_deg (p : P ≠ 0) : (Curve.axis P).natDegree = 2*P.natDegree := by
  rw [Curve.axis,natDegree_mul p (mate_live p),mate_deg,two_mul]

theorem axis_mul (P Q : ℂ[X]) : Curve.axis (P*Q) = Curve.axis P * Curve.axis Q := by
  rw [Curve.axis,Curve.axis,Curve.axis,mate,Polynomial.map_mul]
  exact mul_mul_mul_comm ..

theorem axis_cancel (h : H ≠ 0) (u : Curve.axis (H*P) = Curve.axis (H*Q)) :
    Curve.axis P = Curve.axis Q := by
  rw [axis_mul,axis_mul] at u
  exact mul_left_cancel₀ (mul_ne_zero h (mate_live h)) u

theorem secant_zero (h : Curve.axis P = Curve.axis Q)
    (e : Complex.normSq (P.eval z) = Complex.normSq (Q.eval z)) :
    secant P Q z (conj z) = 0 := by
  by_cases v : Q.eval z = 0
  · have p : P.eval z = 0 := Complex.normSq_eq_zero.mp (by rw [e,v,map_zero])
    rw [secant,v,p,zero_mul,zero_mul,sub_zero]
  have a := congrArg (fun T : ℂ[X] => conj (T.eval z)) h
  simp only [axis_eval,map_mul,starRingEnd_self_apply] at a
  have b := congrArg Complex.ofReal e
  rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self] at b
  have w : conj (Q.eval z) ≠ 0 := by simpa using v
  apply mul_left_cancel₀ w
  rw [mul_zero,secant]
  linear_combination -P.eval z * a + P.eval (conj z) * b

theorem Free.coprime_mirror (f : Free P Q) (c : IsCoprime P Q)
    (e : Curve.axis P = Curve.axis Q) : ∃ a : ℂ, mate P = C a * Q := by
  have d : Q ∣ mate P := c.symm.dvd_of_dvd_mul_left
    (show Q ∣ Curve.axis P by rw [e];exact dvd_mul_right _ _)
  have b := congrArg Polynomial.natDegree e
  rw [axis_deg f.nonzero.1,axis_deg f.nonzero.2] at b
  exact scalar_factor d f.nonzero.2 (mate_live f.nonzero.1) (by rw [mate_deg];omega)

assert_kernel_only secant_zero
assert_kernel_only Free.coprime_mirror
end
end TetraStereo.Clar.Six.Frame
