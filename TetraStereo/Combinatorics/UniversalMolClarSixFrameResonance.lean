import TetraStereo.Combinatorics.UniversalMolClarSixFrameFactors

/-! # Half-turn symmetry descends to a coprime even pair
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {H P Q : ℂ[X]}

def Resonant (P Q : ℂ[X]) := P * turn Q = Q * turn P

theorem Resonant.symm (r : Resonant P Q) : Resonant Q P := Eq.symm r

theorem Resonant.cancel (r : Resonant (H*P) (H*Q)) (h : H ≠ 0) : Resonant P Q := by
  rw [Resonant,turn_mul,turn_mul,mul_mul_mul_comm,mul_mul_mul_comm H Q] at r
  exact mul_left_cancel₀ (mul_ne_zero h (turn_live h)) r

theorem Resonant.left (r : Resonant P Q) (c : IsCoprime P Q) (h : P.eval 0 ≠ 0) :
    turn P = P := by
  have p : P ≠ 0 := fun b => h (by rw [b,eval_zero])
  have d : P ∣ turn P := c.dvd_of_dvd_mul_left (r ▸ dvd_mul_right P (turn Q))
  obtain ⟨a,e⟩ := scalar_factor d p (turn_live p) (turn_degree P).le
  have z : a = 1 := by
    have u := congrArg (Polynomial.eval 0) e
    rw [turn_eval,neg_zero,eval_mul,eval_C] at u
    exact mul_right_cancel₀ h (u.symm.trans (one_mul _).symm)
  rw [e,z,map_one,one_mul]

theorem Resonant.reduce (r : Resonant P Q) (c : IsCoprime P Q) :
    turn P = P ∧ turn Q = Q := by
  rcases no_common c 0 with h|h
  · have e := r.left c h
    rw [Resonant,e,mul_comm Q] at r
    exact ⟨e,mul_left_cancel₀ (show P ≠ 0 from fun b => h (by rw [b,eval_zero])) r⟩
  have e := r.symm.left c.symm h
  rw [Resonant,e,mul_comm P] at r
  exact ⟨mul_left_cancel₀ (show Q ≠ 0 from fun b => h (by rw [b,eval_zero])) r.symm,e⟩

assert_kernel_only Resonant.reduce
end
end TetraStereo.Clar.Six.Frame
