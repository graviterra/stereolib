import TetraStereo.Combinatorics.UniversalMolClarSixCurveLines

/-! # Two modulus identities propagate a common phase up an arithmetic progression
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Polynomial
variable {P Q : ℂ[X]} {x : ℝ} {z c : ℂ}

theorem common_axis (h : axis P = axis Q) (x : ℝ) :
    Complex.normSq (P.eval x) = Complex.normSq (Q.eval x) := by
  apply Complex.ofReal_injective
  rw [←axis_real,←axis_real,h]

theorem axis_zero (h : axis P = axis 0) : P = 0 := by
  apply P.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨x,rfl⟩
  have v := common_axis h x
  simpa using v

theorem vertical (n : Q ≠ 0) : ∃ x : ℝ, ∀ z : ℂ, z.re = x → Q.eval z ≠ 0 := by
  obtain ⟨x,e⟩ := ((Polynomial.finite_setOf_isRoot n).image Complex.re).exists_notMem
  exact ⟨x,fun z h m => e ⟨z,m,h⟩⟩

theorem climb (h : axis P = axis Q) (k : level P = level Q)
    (e : Q.eval z ≠ 0) (b : Q.eval (conj z) ≠ 0) (m : P.eval z = c * Q.eval z) :
    P.eval (z + Complex.I + Complex.I) = c * Q.eval (z + Complex.I + Complex.I) := by
  have r := congrArg (Polynomial.eval z) h
  rw [axis_eval,axis_eval,m,mul_comm c,mul_assoc] at r
  have f := mul_left_cancel₀ e r
  have a : conj (P.eval (conj z)) ≠ 0 := by
    intro t
    rw [t,mul_zero] at f
    exact b (by simpa using f.symm)
  have w := congrArg (Polynomial.eval (z+Complex.I)) k
  rw [level_eval,level_eval,map_add,Complex.conj_I,neg_add_cancel_right] at w
  apply mul_right_cancel₀ a
  rw [w,← f]
  ring

def rung (x : ℝ) (j : ℕ) : ℂ := (x : ℂ) + 2 * j * Complex.I

theorem rung_re (x : ℝ) (j : ℕ) : (rung x j).re = x := by simp [rung]

theorem rung_inj (x : ℝ) : Function.Injective (rung x) := by
  intro i j e
  simpa [rung] using e

theorem ascend (h : axis P = axis Q) (k : level P = level Q)
    (e : ∀ z : ℂ, z.re = x → Q.eval z ≠ 0) (m : P.eval (x : ℂ) = c * Q.eval (x : ℂ)) (j : ℕ) :
    P.eval (rung x j) = c * Q.eval (rung x j) := by
  induction j with
  | zero => simpa [rung] using m
  | succ j ih =>
    have t : rung x (j+1) = rung x j + Complex.I + Complex.I := by
      simp only [rung,Nat.cast_add,Nat.cast_one]
      ring
    rw [t]
    exact climb h k (e _ (rung_re _ _)) (e _ (by rw [Complex.conj_re,rung_re])) ih

assert_kernel_only ascend
end
end TetraStereo.Clar.Six.Curve
