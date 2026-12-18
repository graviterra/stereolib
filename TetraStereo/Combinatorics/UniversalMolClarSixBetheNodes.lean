import TetraStereo.Combinatorics.UniversalMolClarSixBethePhase

/-! # Polynomials of prescribed real roots and their omissions
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {J : Type*} {S : Finset J} {j : J}

def nodes (y : J → ℝ) (S : Finset J) : ℂ[X] := ∏ j ∈ S, (X - C (y j : ℂ))

theorem nodes_eval (y : J → ℝ) (S : Finset J) (z : ℂ) :
    (nodes y S).eval z = ∏ j ∈ S, (z - (y j : ℂ)) := by simp [nodes,eval_prod]

theorem nodes_degree (y : J → ℝ) (S : Finset J) : (nodes y S).natDegree ≤ S.card := by
  rw [nodes]
  exact (natDegree_prod_le ..).trans (by simp)

theorem nodes_real (y : J → ℝ) (S : Finset J) (z : ℂ) :
    conj ((nodes y S).eval z) = (nodes y S).eval (conj z) := by
  simp [nodes_eval]

theorem nodes_vanish (y : J → ℝ) (e : j ∈ S) : (nodes y S).eval (y j : ℂ) = 0 := by
  rw [nodes_eval]
  exact prod_eq_zero e (sub_self _)

theorem nodes_live (y : J → ℝ) (S : Finset J) {z : ℂ} (e : z.im ≠ 0) :
    (nodes y S).eval z ≠ 0 := by
  rw [nodes_eval]
  exact prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun h => e (by rw [h,Complex.ofReal_im])

variable [Fintype J]

def full (y : J → ℝ) := nodes y univ

variable [DecidableEq J]

def part (y : J → ℝ) (j : J) := nodes y (univ.erase j)

theorem factor (y : J → ℝ) (j : J) (z : ℂ) :
    (full y).eval z = (part y j).eval z * (z - (y j : ℂ)) := by
  simp only [full,part,nodes_eval]
  exact (prod_erase_mul _ _ (mem_univ j)).symm

def separation (y : J → ℝ) (j : J) := ∏ l ∈ univ.erase j, (y j - y l)

theorem at_root (y : J → ℝ) (j : J) :
    (part y j).eval (y j : ℂ) = (separation y j : ℂ) := by
  simp [part,nodes_eval,separation]

theorem separated {y : J → ℝ} (m : Function.Injective y) (j : J) :
    separation y j ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun k h => sub_ne_zero.mpr fun e => ?_
  exact (mem_erase.mp h).1 (m e.symm)

assert_kernel_only factor
assert_kernel_only separated
end
end TetraStereo.Clar.Six.Bethe
