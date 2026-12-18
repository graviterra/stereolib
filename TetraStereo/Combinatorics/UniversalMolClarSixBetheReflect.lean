import TetraStereo.Combinatorics.UniversalMolClarSixBetheResidue

/-! # Real coefficients, weighted polynomial sums and conjugate shifts
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {J : Type*} [Fintype J] {P Q : ℂ[X]} {d : ℕ}

def Reflect (P : ℂ[X]) := ∀ z : ℂ, conj (P.eval z) = P.eval (conj z)

theorem Reflect.sub (p : Reflect P) (q : Reflect Q) : Reflect (P - Q) := by
  intro z
  simp [p z,q z]

theorem Reflect.mul (p : Reflect P) (q : Reflect Q) : Reflect (P * Q) := by
  intro z
  simp [p z,q z]

theorem reflect_const (r : ℝ) : Reflect (C (r : ℂ)) := by
  intro z
  simp

theorem reflect_full (t : J → ℝ) : Reflect (full t) := nodes_real t _

theorem reflect_part [DecidableEq J] (t : J → ℝ) (i : J) : Reflect (part t i) :=
  nodes_real t _

def combine (b : J → ℝ) (P : J → ℂ[X]) := ∑ i, C (b i : ℂ) * P i

theorem combine_eval (b : J → ℝ) (P : J → ℂ[X]) (z : ℂ) :
    (combine b P).eval z = ∑ i, (b i : ℂ) * (P i).eval z := by
  simp [combine,eval_finset_sum]

theorem reflect_combine (b : J → ℝ) {P : J → ℂ[X]} (h : ∀ i, Reflect (P i)) :
    Reflect (combine b P) := by
  intro z
  simp [combine_eval,h _ z]

theorem combine_degree (b : J → ℝ) {P : J → ℂ[X]}
    (r : ∀ i, (P i).natDegree ≤ d) : (combine b P).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  simpa using r i

def doublet (P : ℂ[X]) := Polynomial.taylor I P * Polynomial.taylor (-I) P

theorem doublet_eval (P : ℂ[X]) (z : ℂ) :
    (doublet P).eval z = P.eval (z+I) * P.eval (z-I) := by
  simp [doublet,taylor_eval,sub_eq_add_neg]

theorem Reflect.doublet (p : Reflect P) : Reflect (Bethe.doublet P) := by
  intro z
  simp [doublet_eval,p _,sub_eq_add_neg,mul_comm]

theorem doublet_degree (p : P.natDegree ≤ d) : (doublet P).natDegree ≤ 2*d := by
  apply natDegree_mul_le.trans
  rw [natDegree_taylor,natDegree_taylor,two_mul]
  exact Nat.add_le_add p p

assert_kernel_only reflect_combine
assert_kernel_only doublet_degree
end
end TetraStereo.Clar.Six.Bethe
