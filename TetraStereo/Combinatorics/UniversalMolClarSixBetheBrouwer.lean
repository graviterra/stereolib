import TetraStereo.Combinatorics.UniversalMolClarSixBetheSphere

/-! # A bounded continuous self-map of Euclidean space has a fixed point
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Filter Topology
variable {J : Type*} [Fintype J] {f : Box J → Box J} {B : ℝ}

theorem lift_cont (c : Continuous f) (b : ∀ y, ‖f y‖ ≤ B) : Continuous (lift f) := by
  have h : Continuous (fun z : Box (Option J) => z none) := continuous_apply _
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases a : x none = 0
  · have t : Tendsto (fun z : Box (Option J) => ‖z none‖ * B) (𝓝 x) (𝓝 0) := by
      simpa [a] using (h.norm.mul (continuous_const (y := B))).tendsto x
    have w : lift f x = 0 := by rw [lift,a,zero_smul]
    rw [ContinuousAt,w]
    refine squeeze_zero_norm (fun z => ?_) t
    rw [lift,norm_smul]
    exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)
  have d : ContinuousAt scale x :=
    (h.continuousAt.inv₀ a).smul tail_cont.continuousAt
  exact h.continuousAt.smul (c.continuousAt.comp d)

theorem fixed (c : Continuous f) (b : ∀ y, ‖f y‖ ≤ B) :
    ∃ y, y = f y := by
  have t (x : Box (Option J)) : tail (-x) - lift f (-x) = -(tail x - lift f x) := by
    rw [lift_neg,show tail (-x) = -tail x from rfl,neg_sub,neg_sub_neg]
  obtain ⟨x,m,h⟩ := borsuk (tail_cont.sub (lift_cont c b)) t
  have v := sub_eq_zero.mp h
  have w : x none ≠ 0 := by
    intro e
    rw [lift,e,zero_smul] at v
    apply m
    funext i
    cases i with
    | none => exact e
    | some j => exact congrFun v j
  refine ⟨scale x,?_⟩
  change (x none)⁻¹ • tail x = f (scale x)
  rw [v,lift,inv_smul_smul₀ w]

assert_kernel_only fixed
end
end TetraStereo.Clar.Six.Bethe
