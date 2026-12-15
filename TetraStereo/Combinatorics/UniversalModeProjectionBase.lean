import TetraStereo.Combinatorics.HexagonStrip

/-! # Linear combination of spatial modes -/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip
noncomputable section

variable {M : Type} [Fintype M]

def project (u : M → V) (x : M → ℝ) := ∑ i, x i • u i

theorem project_add (u : M → V) (x y : M → ℝ) :
    project u (x+y) = project u x + project u y := by
  simp [project,add_smul,Finset.sum_add_distrib]

theorem project_smul (u : M → V) (a : ℝ) (x : M → ℝ) :
    project u (a • x) = a • project u x := by
  simp [project,Finset.smul_sum,mul_smul]

theorem project_change (u v : M → V) (m : M) (same : ∀ i, i ≠ m → v i = u i)
    (x : M → ℝ) : project v x = project u x + x m • (v m - u m) := by
  rw [← sub_eq_iff_eq_add',project,project,← Finset.sum_sub_distrib,Finset.sum_eq_single m]
  · rw [smul_sub]
  · intro i _ ne
    rw [same i ne,sub_self]
  simp

assert_kernel_only project_add
assert_kernel_only project_smul
assert_kernel_only project_change
end
end TetraStereo.Combinatorics.Universal.Mode
