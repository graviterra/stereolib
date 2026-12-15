import TetraStereo.Combinatorics.UniversalFlipCut
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Affine independence from squared-distance cuts
-/

namespace TetraStereo.Combinatorics.Universal.Flip

variable {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pd_sq_dist_iff (x : I → E) :
    PD (fun i j => ‖x i - x j‖^2) ↔ AffineIndependent ℝ x := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro hd v hz hs i
    rw [Finset.weightedVSub_eq_linear_combination _ hz] at hs
    by_contra h
    have nz : v ≠ 0 := fun e => h (congrFun e i)
    have pos := hd v hz nz
    rw [form_sq_dist x v hz,hs,norm_zero] at pos
    norm_num at pos
  intro ha v hz ne
  have nz : ∑ i, v i • x i ≠ 0 := by
    intro h
    apply ne
    apply funext
    exact ha v hz (by rw [Finset.weightedVSub_eq_linear_combination _ hz]; exact h)
  rw [form_sq_dist x v hz]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz))

theorem cuts_affine {lo hi : I → I → ℝ} (test : ∀ c, Split c → PD (cut lo hi c))
    (x : I → E) (hx : Box lo hi (fun i j => ‖x i - x j‖^2)) : AffineIndependent ℝ x :=
  (pd_sq_dist_iff x).mp ((cut_iff lo hi (fun i j => (hx i j).1.trans (hx i j).2)).mp test _ hx)

assert_kernel_only pd_sq_dist_iff
assert_kernel_only cuts_affine

end TetraStereo.Combinatorics.Universal.Flip
