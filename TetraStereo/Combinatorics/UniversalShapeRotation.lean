import TetraStereo.Combinatorics.HexagonOrbitFrame
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Aligning one vector while fixing a previously aligned vector

Reflect in the bisector, then in a plane containing both target vectors.
The two orientation reversals cancel. The second plane exists even if the
targets are linearly dependent, and either target may be zero.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Shape

open HexagonStrip HexagonOrbit Submodule
open scoped InnerProductSpace

noncomputable section

abbrev Motion := V ≃ₗᵢ[ℝ] V

def Direct (R : Motion) : Prop :=
  ∀ x y z, det (R x) (R y) (R z) = det x y z

theorem Direct.trans {R S : Motion} (hR : Direct R) (hS : Direct S) :
    Direct (R.trans S) := fun x y z => (hS (R x) (R y) (R z)).trans (hR x y z)

private theorem normal (a b : V) : ∃ n : V, n ≠ 0 ∧ ⟪a,n⟫_ℝ = 0 ∧ ⟪b,n⟫_ℝ = 0 := by
  let pair : Bool → V := fun t => if t then a else b
  let U := span ℝ (Set.range pair)
  have hU : Uᗮ ≠ ⊥ := by
    rw [Ne,orthogonal_eq_bot_iff]
    intro he
    have hu : Module.finrank ℝ U ≤ Fintype.card Bool := finrank_range_le_card pair
    rw [he,finrank_top] at hu
    norm_num [V] at hu
  obtain ⟨n,hn,ne⟩ := exists_mem_ne_zero_of_ne_bot hU
  exact ⟨n,ne,hn a (subset_span ⟨true,rfl⟩),hn b (subset_span ⟨false,rfl⟩)⟩

private def mirror (n : V) : Motion := (ℝ ∙ n)ᗮ.reflection

private theorem mirror_fixed {n x : V} (h : ⟪x,n⟫_ℝ = 0) : mirror n x = x :=
  reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr h)

private theorem mirror_sub (n x : V) : ∃ a : ℝ, mirror n x = x - a • n := by
  refine ⟨2 * (⟪n,x⟫_ℝ / ‖n‖^2),?_⟩
  rw [mirror,reflection_orthogonal_apply,reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id,id_eq,two_smul]
  module

private theorem det_witness (n : V) (hne : n ≠ 0) : ∃ a b, det n a b ≠ 0 := by
  by_contra! h
  have x := h !₂[0,1,0] !₂[0,0,1]
  have y := h !₂[0,0,1] !₂[1,0,0]
  have z := h !₂[1,0,0] !₂[0,1,0]
  simp [det] at x y z
  apply hne
  ext i
  fin_cases i
  · exact x
  · exact y
  exact z

private theorem mirror_det (n : V) (hne : n ≠ 0) (x y z : V) :
    det (mirror n x) (mirror n y) (mirror n z) = -det x y z := by
  obtain ⟨a,b,hab⟩ := det_witness n hne
  have flip : det (mirror n n) (mirror n a) (mirror n b) = -det n a b := by
    obtain ⟨r,hr⟩ := mirror_sub n a
    obtain ⟨s,hs⟩ := mirror_sub n b
    rw [hr,hs,mirror,reflection_orthogonalComplement_singleton_eq_neg]
    simp [det]
    ring
  have h := mixed_gram (mirror n n) (mirror n a) (mirror n b)
    (mirror n x) (mirror n y) (mirror n z)
  simp only [LinearIsometryEquiv.inner_map_map] at h
  rw [flip,← mixed_gram] at h
  apply mul_left_cancel₀ hab
  linear_combination -h

theorem align (a x y : V) (length : ‖x‖ = ‖y‖) (fixed : ⟪a,x⟫_ℝ = ⟪a,y⟫_ℝ) :
    ∃ R : Motion, Direct R ∧ R a = a ∧ R x = y := by
  by_cases e : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ V,fun _ _ _ => rfl,rfl,e⟩
  obtain ⟨n,hne,ha,hy⟩ := normal a y
  refine ⟨(mirror (x-y)).trans (mirror n),?_,?_,?_⟩
  · intro u v w
    simp only [LinearIsometryEquiv.trans_apply,mirror_det n hne,mirror_det (x-y) (sub_ne_zero.mpr e),
      neg_neg]
  · have h : ⟪a,x-y⟫_ℝ = 0 := by rw [inner_sub_right,fixed,sub_self]
    rw [LinearIsometryEquiv.trans_apply,mirror_fixed h,mirror_fixed ha]
  · have h : mirror (x-y) x = y := reflection_sub length
    rw [LinearIsometryEquiv.trans_apply,h,mirror_fixed hy]

assert_kernel_only align

end

end TetraStereo.Combinatorics.UniversalStereo.Shape
