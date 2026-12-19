import TetraStereo.Combinatorics.UniversalPathMotion
import TetraStereo.Combinatorics.UniversalMolSpatialAxisSign
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Choosing a direct motion on a planar fragment

A common squared-distance table fixes products of volumes. On all of
space, a unit reference frame therefore determines the sign of a motion.
An affine reflection can change that sign without moving any point of a
given plane, including any prescribed three points in three dimensions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Path.Motion
open HexagonStrip Intrinsic.Hinge Module
open scoped InnerProductSpace

theorem unit_det : ∃ w x y z : V, det (x-w) (y-w) (z-w) = 1 := by
  refine ⟨0,!₂[1,0,0],!₂[0,1,0],!₂[0,0,1],?_⟩
  norm_num [det,Matrix.cons_val_two]

theorem det_cases (T : Motion) :
    (∀ w x y z, det (T x-T w) (T y-T w) (T z-T w) = det (x-w) (y-w) (z-w)) ∨
    (∀ w x y z, det (T x-T w) (T y-T w) (T z-T w) = -det (x-w) (y-w) (z-w)) := by
  obtain ⟨a,b,c,d,one⟩ := unit_det
  have eq (i j : V) : ‖T i-T j‖^2 = ‖i-j‖^2 := by
    rw [← dist_eq_norm,← dist_eq_norm,T.dist_eq]
  have mix := Atlas.volume_product (p := T) (q := id) eq a b c d
  simp only [volumeAt,id_eq,one,one_mul] at mix
  have sq := mix a b c d
  rw [one,← pow_two] at sq
  rcases sq_eq_one_iff.mp sq with pos|neg
  · left
    simpa only [pos,one_mul] using mix
  right
  intro w x y z
  have eq' := mix w x y z
  rw [neg,neg_one_mul,neg_eq_iff_eq_neg] at eq'
  exact eq'

theorem triangle_plane (o x y : V) : ∃ n : V, n ≠ 0 ∧
    ⟪n,x-o⟫_ℝ = 0 ∧ ⟪n,y-o⟫_ℝ = 0 := by
  let f : Fin 2 → V := ![x-o,y-o]
  let K := Submodule.span ℝ (Set.range f)
  have low : finrank ℝ K ≤ 2 := by
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℝ) f
  have nz : Kᗮ ≠ ⊥ := by
    intro h
    have dim := K.finrank_add_finrank_orthogonal
    rw [h,finrank_bot,finrank_euclideanSpace_fin] at dim
    omega
  obtain ⟨n,mem,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  rw [Submodule.mem_orthogonal'] at mem
  exact ⟨n,ne,mem _ (Submodule.subset_span ⟨0,rfl⟩),mem _ (Submodule.subset_span ⟨1,rfl⟩)⟩

/-- A reflection through the affine plane with normal n through o. -/
theorem reflect_plane (n o : V) (hn : n ≠ 0) :
    ∃ R : Motion, (∀ x, ⟪n,x-o⟫_ℝ = 0 → R x = x) ∧
      ∀ w x y z, det (R x-R w) (R y-R w) (R z-R w) = -det (x-w) (y-w) (z-w) := by
  let f (x : V) := refl n (x-o) + o
  have dist (i j : V) : ‖i-j‖^2 = ‖f i-f j‖^2 := by
    simp only [f,add_sub_add_right_eq_sub,refl_dist,sub_sub_sub_cancel_right]
  obtain ⟨R,h⟩ := (motion_iff (p := id) (q := f)).mp dist
  refine ⟨R,?_,?_⟩
  · intro x hx
    simpa [f,Intrinsic.Hinge.refl,hx] using h x
  intro w x y z
  simp only [id_eq] at h
  simp only [h,f,add_sub_add_right_eq_sub,← refl_sub,sub_sub_sub_cancel_right,refl_det hn]

theorem orient_plane (T : Motion) (n o : V) (hn : n ≠ 0) :
    ∃ U : Motion, (∀ x, ⟪n,x-o⟫_ℝ = 0 → U x = T x) ∧
      ∀ w x y z, det (U x-U w) (U y-U w) (U z-U w) = det (x-w) (y-w) (z-w) := by
  rcases det_cases T with pos|neg
  · exact ⟨T,fun _ _ => rfl,pos⟩
  obtain ⟨R,fix,flip⟩ := reflect_plane n o hn
  refine ⟨T * R,fun x hx => ?_,fun w x y z => ?_⟩
  · rw [IsometryEquiv.mul_apply,fix _ hx]
  simp only [IsometryEquiv.mul_apply,neg,flip,neg_neg]

assert_kernel_only unit_det
assert_kernel_only det_cases
assert_kernel_only triangle_plane
assert_kernel_only reflect_plane
assert_kernel_only orient_plane
end TetraStereo.Combinatorics.UniversalStereo.Path.Motion
