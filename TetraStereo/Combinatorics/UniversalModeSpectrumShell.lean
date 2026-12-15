import TetraStereo.Combinatorics.UniversalModeSpectrum
import Mathlib.Tactic.Ring

/-! # Cyclic distance sums share one basis

On a finite additive commutative group the shift by j and its reverse
give a symmetric Laplacian. Every directed start is counted, including
both directions when j has order two. Zero shift gives the zero matrix.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open Matrix
open scoped Matrix
noncomputable section

variable {I : Type} [AddCommGroup I] [DecidableEq I]

def shell (j : I) : Matrix I I ℝ := Matrix.of fun i k =>
  (if i = k then 2 else 0) - (if i+j = k then 1 else 0) - (if i-j = k then 1 else 0)

theorem shell_symmetric (j : I) : (shell j).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i k
  have f : k+j = i ↔ i-j = k := by rw [sub_eq_iff_eq_add,eq_comm]
  have g : k-j = i ↔ i+j = k := by rw [sub_eq_iff_eq_add,eq_comm]
  simp only [shell,Matrix.of_apply,star_trivial,f,g,eq_comm (a:=k) (b:=i)]
  ring

variable [Fintype I]

theorem shell_mulVec (j : I) (x : I → ℝ) (i : I) :
    (shell j *ᵥ x) i = 2*x i - x (i+j) - x (i-j) := by
  simp [shell,Matrix.mulVec,dotProduct,sub_mul,ite_mul,Finset.sum_sub_distrib]

theorem shell_commute (j k : I) : Commute (shell j) (shell k) := by
  apply Matrix.mulVec_injective
  funext x i
  simp only [← Matrix.mulVec_mulVec,shell_mulVec,sub_eq_add_neg,
    add_right_comm i j k,add_right_comm i j (-k),add_right_comm i (-j) k,
    add_right_comm i (-j) (-k)]
  ring

theorem shell_spectrum :
    ∃ (U : Matrix I I ℝ) (w : I → I → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ∀ j, shell j = U * diagonal (w j) * Uᵀ :=
  simultaneous shell shell_symmetric shell_commute

theorem shell_energy (j : I) (x : I → ℝ) :
    ∑ i, (x i - x (i+j))^2 = ∑ i, ∑ k, shell j i k * (x i * x k) := by
  have row (i : I) : (∑ k, shell j i k * (x i * x k)) =
      x i * (2*x i - x (i+j) - x (i-j)) := by
    rw [← shell_mulVec]
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have shift (f : I → ℝ) : ∑ i, f (i+j) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight j) f
  have mixed : (∑ i, x (i+j) * x i) = ∑ i, x i * x (i-j) := by
    simpa using shift (fun i => x i * x (i-j))
  simp only [row,sub_sq,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [shift (fun i => (x i)^2),← mixed]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

assert_kernel_only shell_symmetric
assert_kernel_only shell_mulVec
assert_kernel_only shell_commute
assert_kernel_only shell_spectrum
assert_kernel_only shell_energy
end
end TetraStereo.Combinatorics.Universal.Mode
