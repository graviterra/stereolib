import TetraStereo.Combinatorics.UniversalFlipLiftRealize
import TetraStereo.Combinatorics.UniversalFlipLiftContinuity

/-!
# Continuous choice of a realization with nonnegative orientation

This choice works on the entire squared-distance cone, including
collisions, collinear configurations and the coplanar locus.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Shape

open HexagonStrip
open scoped MatrixOrder

theorem canonical_continuous {X : Type} [TopologicalSpace X]
    (s : X → Fin 4 → Fin 4 → ℝ) (cont : ∀ i j, Continuous fun t => s t i j)
    (psd : ∀ t, (gramOf (s t)).PosSemidef) (i : Fin 4) :
    Continuous fun t => canonical (s t) i := by
  have cg : Continuous (fun t => gramOf (s t)) := by
    apply continuous_matrix
    intro i j
    exact (((cont 0 i.succ).add (cont 0 j.succ)).sub (cont i.succ j.succ)).div_const 2
  have cr := continuous_psd_sqrt _ cg psd
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i =>
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun j => cr.matrix_elem i j)

theorem canonical_nonneg (s : Fin 4 → Fin 4 → ℝ) :
    0 ≤ volumeAt 0 (canonical s) 1 2 3 := by
  rw [canonical,fromRows_volume]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).det_nonneg

theorem canonical_volume (p : Fin 4 → V) :
    volumeAt 0 (canonical (fun i j => ‖p i-p j‖^2)) 1 2 3 = |volumeAt 0 p 1 2 3| := by
  let s := fun i j => ‖p i-p j‖^2
  have d : (fun i j => ‖canonical s i - canonical s j‖^2) = s :=
    funext fun i => funext fun j =>
      canonical_dist s (fun a b => by unfold s; rw [norm_sub_rev]) (by simp [s]) (gramOf_psd p) i j
  have h := gramOf_det (canonical s)
  rw [d] at h
  apply (sq_eq_sq₀ (canonical_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs]
  exact h.symm.trans (gramOf_det p)

assert_kernel_only canonical_continuous
assert_kernel_only canonical_nonneg
assert_kernel_only canonical_volume

end TetraStereo.Combinatorics.UniversalStereo.Shape
