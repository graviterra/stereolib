import TetraStereo.Combinatorics.UniversalMolClarParityLine

/-! # A local chart at a point of maximal rank -/
namespace TetraStereo.Clar.Parity
open Metric Filter
open scoped Classical Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : E → E} {x : E} {L B : E →L[ℝ] E}

theorem local_chart [CompleteSpace E] (c : ContDiff ℝ 1 F) (d : HasFDerivAt F L x)
    (b : ∀ z, L (B (L z)) = L z) :
    ∃ H G : E → E, Continuous H ∧ Tendsto G (𝓝 (H x)) (𝓝 x) ∧
      (∀ᶠ z in 𝓝 x, G (H z) = z) ∧
      ∀ᶠ y in 𝓝 (H x), DifferentiableAt ℝ G y ∧ H (G y) = y ∧ L (B (F (G y))) = L y := by
  let H (z) := z + B (F z - L z)
  have reg : ContDiff ℝ 1 H :=
    contDiff_id.add (B.contDiff.comp (c.sub L.contDiff))
  have a : ContDiffAt ℝ 1 H x := reg.contDiffAt
  have D : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap x := by
    have e := (hasFDerivAt_id (𝕜 := ℝ) x).add
      (B.hasFDerivAt.comp x (d.sub L.hasFDerivAt))
    simpa [H,Function.comp_def] using e
  let G := a.localInverse D one_ne_zero
  have smooth : ContDiffAt ℝ 1 G (H x) := a.to_localInverse D one_ne_zero
  have k := a.hasStrictFDerivAt' D one_ne_zero
  refine ⟨H,G,reg.continuous,k.localInverse_tendsto,k.eventually_left_inverse,?_⟩
  filter_upwards [smooth.eventually (by norm_num),k.eventually_right_inverse] with y e inv
  refine ⟨e.differentiableAt one_ne_zero,inv,?_⟩
  have h : L (H (G y)) = L y := congrArg L inv
  unfold H at h
  rw [map_add,map_sub,map_sub,b,add_comm,sub_add_cancel] at h
  exact h

theorem chart_factor (c : ContDiff ℝ 1 F) (d : DifferentiableAt ℝ G x)
    (e : ∀ᶠ y in 𝓝 x, L (B (F (G y))) = L y) :
    ∀ v, L (B ((fderiv ℝ F (G x)) ((fderiv ℝ G x) v))) = L v := by
  have k := (c.differentiable one_ne_zero (G x)).hasFDerivAt.comp x d.hasFDerivAt
  have u := L.hasFDerivAt.comp x (B.hasFDerivAt.comp x k)
  have w := u.unique (L.hasFDerivAt.congr_of_eventuallyEq e)
  exact fun v => DFunLike.congr_fun w v

assert_kernel_only local_chart
assert_kernel_only chart_factor
end
end TetraStereo.Clar.Parity
