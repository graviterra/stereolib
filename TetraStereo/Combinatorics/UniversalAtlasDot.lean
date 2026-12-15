import TetraStereo.Combinatorics.UniversalAtlasBase

/-!
# Inner products across two local frames

The four labels need not be distinct. In particular, any two oriented
edges have a determined inner product once their cross distances are
shared. No common origin is required for this polarization formula.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type}

def qdot (D : I → I → ℚ) (i j k l : I) := (D i l + D j k - D i k - D j l)/2

theorem qdot_real {D : I → I → ℚ} {p : I → V}
    (h : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) (i j k l : I) :
    (qdot D i j k l : ℝ) = ⟪p i-p j,p k-p l⟫_ℝ := by
  unfold qdot
  push_cast
  rw [← h,← h,← h,← h]
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

assert_kernel_only qdot_real
end TetraStereo.Combinatorics.UniversalStereo.Atlas
