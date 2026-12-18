import TetraStereo.Combinatorics.UniversalMolClarSixFrameResonance

/-! # Accounting for degree lost when a real plane is folded by squaring
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q H A B : ℂ[X]} {m : ℕ}

structure Descent (m : ℕ) (P Q H A B : ℂ[X]) : Prop where
  live : H ≠ 0
  roots : Paired H
  free : Free A B
  first : H.natDegree + 2*A.natDegree ≤ m
  second : H.natDegree + 2*B.natDegree ≤ m
  reality : H.natDegree = 0 → Reflect A ∧ Reflect B
  left : P = H * Polynomial.expand ℂ 2 A
  right : Q = H * Polynomial.expand ℂ 2 B

theorem descend (f : Free P Q) (r : Resonant P Q)
    (t : Reflect P) (u : Reflect Q) (p : P.natDegree ≤ m) (q : Q.natDegree ≤ m) :
    ∃ H A B, Descent m P Q H A B := by
  obtain ⟨H,V,W,rfl,rfl,c,y⟩ := f.factor
  have h := left_ne_zero_of_mul f.nonzero.1
  obtain ⟨e,d⟩ := (r.cancel h).reduce c
  let A := Polynomial.contract 2 V
  let B := Polynomial.contract 2 W
  have a : Polynomial.expand ℂ 2 A = V := compressed e
  have b : Polynomial.expand ℂ 2 B = W := compressed d
  refine ⟨H,A,B,h,paired c t u,Free.contract ?_,?_,?_,?_,by rw [a],by rw [b]⟩
  · rw [a,b]
    exact f.cancel
  · rw [natDegree_mul h (right_ne_zero_of_mul f.nonzero.1),←a,natDegree_expand] at p
    omega
  · rw [natDegree_mul h (right_ne_zero_of_mul f.nonzero.2),←b,natDegree_expand] at q
    omega
  intro z
  rw [y z,one_mul] at t u
  exact ⟨real_contract t,real_contract u⟩

theorem Descent.at_square (h : Descent m P Q H A B) {z : ℂ}
    (p : H.eval z ≠ 0) (e : secant P Q z (conj z) = 0) :
    secant A B (z^2) (conj (z^2)) = 0 := by
  have u : H.eval (conj z) ≠ 0 := fun v => p (by simpa using h.roots _ v)
  rw [h.left,h.right] at e
  simp only [secant,eval_mul,expand_eval] at e
  apply mul_left_cancel₀ (mul_ne_zero p u)
  rw [mul_zero,secant,map_pow]
  linear_combination e

assert_kernel_only descend
assert_kernel_only Descent.at_square
end
end TetraStereo.Clar.Six.Frame
