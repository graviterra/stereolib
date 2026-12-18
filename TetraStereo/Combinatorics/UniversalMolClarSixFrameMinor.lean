import TetraStereo.Combinatorics.UniversalMolClarSixFrameClosure

/-! # Coefficient minors and secants of two polynomials
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {P Q : ℂ[X]} {i j n : ℕ}

def minor (P Q : ℂ[X]) (i j : ℕ) := P.coeff i * Q.coeff j - Q.coeff i * P.coeff j

def Free (P Q : ℂ[X]) := ∃ i j, minor P Q i j ≠ 0

def secant (P Q : ℂ[X]) (z w : ℂ) := P.eval z * Q.eval w - Q.eval z * P.eval w

def Silent (P Q : ℂ[X]) (S : Finset ℂ) := ∀ z ∈ S, secant P Q z (conj z) = 0

structure Pins (P Q : ℂ[X]) (i j : ℕ) : Prop where
  left : P.coeff i = 1
  right : Q.coeff j = 1
  lower : Q.coeff i = 0
  upper : P.coeff j = 0

theorem Pins.free (p : Pins P Q i j) : Free P Q := by
  exact ⟨i,j,by simp [minor,p.left,p.right,p.lower,p.upper]⟩

theorem Pins.ne (p : Pins P Q i j) : i ≠ j := by
  intro e
  exact one_ne_zero (p.left.symm.trans (e.symm ▸ p.upper))

theorem index_bound (u : P.natDegree ≤ n) (v : Q.natDegree ≤ n)
    (h : minor P Q i j ≠ 0) : i ≤ n ∧ j ≤ n := by
  constructor
  · by_contra! l
    exact h (by simp [minor,coeff_eq_zero_of_natDegree_lt (u.trans_lt l),
      coeff_eq_zero_of_natDegree_lt (v.trans_lt l)])
  by_contra! l
  exact h (by simp [minor,coeff_eq_zero_of_natDegree_lt (u.trans_lt l),
    coeff_eq_zero_of_natDegree_lt (v.trans_lt l)])

theorem Free.nonzero (f : Free P Q) : P ≠ 0 ∧ Q ≠ 0 := by
  obtain ⟨i,j,h⟩ := f
  constructor <;> rintro rfl <;> exact h (by simp [minor])

theorem Free.positive (f : Free P Q) (u : P.natDegree ≤ n) (v : Q.natDegree ≤ n) :
    0 < n := by
  obtain ⟨i,j,h⟩ := f
  have e := index_bound u v h
  have d : i ≠ j := by rintro rfl; exact h (by simp [minor,mul_comm])
  omega

theorem Free.relation (f : Free P Q) {a b : ℂ} (h : C a * P = C b * Q) :
    a = 0 ∧ b = 0 := by
  obtain ⟨i,j,t⟩ := f
  have e (k : ℕ) : a * P.coeff k = b * Q.coeff k := by
    simpa only [coeff_C_mul] using congrArg (fun U : ℂ[X] => U.coeff k) h
  constructor
  · refine (mul_eq_zero.mp (show a * minor P Q i j = 0 from ?_)).resolve_right t
    unfold minor
    linear_combination Q.coeff j * e i - Q.coeff i * e j
  refine (mul_eq_zero.mp (show b * minor P Q i j = 0 from ?_)).resolve_right t
  unfold minor
  linear_combination P.coeff j * e i - P.coeff i * e j

assert_kernel_only Free.relation
end
end TetraStereo.Clar.Six.Frame
