import TetraStereo.Engine.RingRotorSplitMatrixRelative

/-! # A slow vector controls inverse growth along the visible direction -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Planar
variable {S : Model (Fin 2)} (H : S.Planar ρ α σ axis)
include H

lemma bijective (j : ℕ) : Function.Bijective (S.P j).toLinearMap := by
  have hi : Function.Injective (S.P j).toLinearMap := by
    intro x y h
    apply sub_eq_zero.mp
    by_contra hn
    have hh := H.nonzero j hn
    change S.P j x = S.P j y at h
    rw [map_sub,h,sub_self,norm_zero] at hh
    exact lt_irrefl _ hh
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def inverse (j : ℕ) : Plane →L[ℝ] Plane :=
  (LinearEquiv.ofBijective _ (H.bijective j)).symm.toLinearMap.toContinuousLinearMap

lemma cancel_left (j : ℕ) (x : Plane) : H.inverse j (S.P j x) = x :=
  (LinearEquiv.ofBijective _ (H.bijective j)).symm_apply_apply _

lemma cancel_right (j : ℕ) (x : Plane) : S.P j (H.inverse j x) = x :=
  (LinearEquiv.ofBijective _ (H.bijective j)).apply_symm_apply _

def inverseRow (L : Plane →L[ℝ] ℝ) (j : ℕ) :=
  ((-1:ℝ)^j) • L.comp (H.inverse j)

lemma inverseRow_norm (L : Plane →L[ℝ] ℝ) (j : ℕ) (x : Plane) :
    ‖H.inverseRow L j x‖ = |L (H.inverse j x)| := by
  simp [inverseRow,Real.norm_eq_abs]

def Uniform (a : Plane) (L : Plane →L[ℝ] ℝ) : Prop :=
  ∃ C > 0, (∀ j, 1 / ‖S.P j a‖ ≤ ‖H.inverseRow L j‖ ∧
    ‖H.inverseRow L j‖ ≤ C / ‖S.P j a‖) ∧
    ∀ j n : ℕ, j ≤ n →
      ‖(S.P n).comp (H.inverse j)‖ ≤ C * ‖S.P n a‖ / ‖S.P j a‖

theorem joint_inverse (ha : a ≠ 0) (hs : S.Slow a) {L : Plane →L[ℝ] ℝ}
    (hu : L a = 1) (hl : ∀ x, Tendsto (fun n => S.slope a n x) atTop (𝓝 (L x))) :
    H.Uniform a L := by
  obtain ⟨C,hC,h⟩ := H.relative_bound ha hs
  have hp := fun n => H.nonzero n ha
  refine ⟨C,hC,fun j => ⟨?_,?_⟩,fun j n hj => ?_⟩
  · have he := (H.inverseRow L j).le_opNorm (S.P j a)
    rw [H.inverseRow_norm,H.cancel_left,hu,abs_one] at he
    exact (div_le_iff₀ (hp j)).mpr he
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [H.inverseRow_norm,div_mul_eq_mul_div, mul_div_assoc]
    apply le_of_tendsto (hl (H.inverse j x)).abs
    filter_upwards [eventually_ge_atTop j] with n hn
    have he := (H.slope_le ha (H.inverse j x) n).trans (h j n hn (H.inverse j x))
    rwa [relative,H.cancel_right] at he
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have he := h j n hj (H.inverse j x)
    rw [relative,relative,H.cancel_right] at he
    refine ((div_le_iff₀ (hp n)).mp he).trans_eq ?_
    ring

assert_kernel_only cancel_left
assert_kernel_only cancel_right
assert_kernel_only joint_inverse
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
