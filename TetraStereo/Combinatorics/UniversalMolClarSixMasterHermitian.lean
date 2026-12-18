import TetraStereo.Combinatorics.UniversalMolClarSixMasterPatch

/-! # Comparison with arbitrary Hermitian quadratic measurements
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {d t : ℕ}

def RankOne (d t : ℕ) := ∃ V : Fin t → Fin d → ℂ, Recovers V

def value (A : Fin d → Fin d → ℂ) (x : Fin d → ℂ) :=
  ∑ i, ∑ j, conj (x i) * A i j * x j

def Hermitian (d t : ℕ) :=
  ∃ A : Fin t → Fin d → Fin d → ℂ, (∀ l i j, conj (A l i j) = A l j i) ∧
    ∀ x y, (∀ l, value (A l) x = value (A l) y) →
      ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y

def outer (v : Fin d → ℂ) (i j : Fin d) := v i * conj (v j)

theorem outer_value (v x : Fin d → ℂ) :
    value (outer v) x = ↑(Complex.normSq (innerValue v x)) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [value,outer,innerValue,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem RankOne.hermitian (h : RankOne d t) : Hermitian d t := by
  obtain ⟨V,u⟩ := h
  refine ⟨fun l => outer (V l),?_,fun x y e => u x y (fun l => ?_)⟩
  · intro l i j
    simp [outer,mul_comm]
  have a := e l
  rw [outer_value,outer_value] at a
  exact Complex.ofReal_injective a

theorem possible (h : 3 ≤ alpha (d-1)) : RankOne d (4*d-6) := rank_one h

assert_kernel_only outer_value
assert_kernel_only RankOne.hermitian
assert_kernel_only possible
end
end TetraStereo.Clar.Six.Master
