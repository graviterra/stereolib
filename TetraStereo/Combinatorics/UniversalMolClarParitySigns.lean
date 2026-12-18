import TetraStereo.Combinatorics.UniversalMolClarParitySquare
import TetraStereo.Combinatorics.UniversalMolClarParitySingleton

/-! # Changing the signs of coordinate axes

For a regular point in any open orthant, orient the input axes
towards that point. The change of signs commutes with the folding
reflection and does not change a coordinate hyperplane.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι]

def signs (y : Space ι) : Space ι ≃L[ℝ] Space ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z i => if y i < 0 then -z i else z i
      invFun := fun z i => if y i < 0 then -z i else z i
      map_add' := by
        intro z w
        funext i
        split <;> simp [*]; ring
      map_smul' := by
        intro t w
        funext i
        split <;> simp [*]
      left_inv := by intro z;funext i;by_cases h : y i < 0 <;> simp [h]
      right_inv := by intro z;funext i;by_cases h : y i < 0 <;> simp [h] }

theorem signs_apply (y z : Space ι) (i : ι) :
    signs y z i = if y i < 0 then -z i else z i := rfl

theorem signs_involution (y z : Space ι) : signs y (signs y z) = z :=
  (signs y).symm_apply_apply z

theorem signs_abs (y z : Space ι) (i : ι) : |signs y z i| = |z i| := by
  rw [signs_apply]
  split <;> simp

theorem signs_zero (y z : Space ι) (i : ι) (p : z i = 0) : signs y z i = 0 := by
  simp [signs_apply,p]

theorem signs_pos {y : Space ι} (p : ∀ i, y i ≠ 0) : signs y y ∈ positive ι := by
  intro i
  rw [signs_apply]
  rcases lt_or_gt_of_ne (p i) with h|h <;> split <;> linarith

theorem signs_twist (y z : Space ι) (R : Finset ι) :
    signs y (twist R z) = twist R (signs y z) := by
  funext i
  simp only [signs_apply,twist]
  split_ifs <;> simp

theorem signs_opposite (y z : Space ι) (i : ι) (p : 0 ≤ z i) (n : y i ≠ 0) :
    signs y z i ≠ -y i := by
  rw [signs_apply]
  rcases lt_or_gt_of_ne n with h|h <;> split <;> intro e <;> linarith

assert_kernel_only signs_involution
end
end TetraStereo.Clar.Parity
