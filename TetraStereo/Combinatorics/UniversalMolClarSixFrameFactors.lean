import TetraStereo.Combinatorics.UniversalMolClarSixFrameParity

/-! # Coprime reduction and conjugate pairing of erased probe positions
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q H : ℂ[X]} {z : ℂ}

theorem Free.factor (f : Free P Q) :
    ∃ H A B : ℂ[X], P = H*A ∧ Q = H*B ∧ IsCoprime A B ∧
      (H.natDegree = 0 → H = 1) := by
  by_cases h : IsCoprime P Q
  · exact ⟨1,P,Q,by simp,by simp,h,fun _ => rfl⟩
  let D := GCDMonoid.gcd P Q
  have w : D ≠ 0 := gcd_ne_zero_of_right f.nonzero.2
  refine ⟨D,P/D,Q/D,
    (EuclideanDomain.mul_div_cancel' w (gcd_dvd_left P Q)).symm,
    (EuclideanDomain.mul_div_cancel' w (gcd_dvd_right P Q)).symm,
    isCoprime_div_gcd_div_gcd f.nonzero.2,?_⟩
  intro e
  apply (h ((gcd_isUnit_iff P Q).mp ?_)).elim
  exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree w,e];rfl)

theorem no_common (c : IsCoprime P Q) (z : ℂ) :
    P.eval z ≠ 0 ∨ Q.eval z ≠ 0 := by
  obtain ⟨A,B,e⟩ := c
  by_contra! h
  have u := congrArg (Polynomial.eval z) e
  rw [eval_add,eval_mul,eval_mul,h.1,h.2] at u
  simp at u

theorem both_roots (c : IsCoprime P Q)
    (p : (H*P).eval z = 0) (q : (H*Q).eval z = 0) : H.eval z = 0 := by
  rw [eval_mul] at p q
  rcases no_common c z with a|b
  · exact (mul_eq_zero.mp p).resolve_right a
  exact (mul_eq_zero.mp q).resolve_right b

def Paired (H : ℂ[X]) := ∀ z, H.eval z = 0 → H.eval (conj z) = 0

theorem paired (c : IsCoprime P Q) (p : Reflect (H*P)) (q : Reflect (H*Q)) :
    Paired H := by
  intro z h
  exact both_roots c (by rw [←p,eval_mul,h,zero_mul,map_zero])
    (by rw [←q,eval_mul,h,zero_mul,map_zero])

theorem scalar_factor (d : P ∣ Q) (p : P ≠ 0) (q : Q ≠ 0)
    (h : Q.natDegree ≤ P.natDegree) : ∃ c : ℂ, Q = C c * P := by
  obtain ⟨U,rfl⟩ := d
  rw [natDegree_mul p (right_ne_zero_of_mul q)] at h
  exact ⟨U.coeff 0,by rw [←eq_C_of_natDegree_eq_zero (p := U) (by omega),mul_comm]⟩

assert_kernel_only Free.factor
assert_kernel_only paired
end
end TetraStereo.Clar.Six.Frame
