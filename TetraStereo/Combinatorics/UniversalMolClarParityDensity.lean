import TetraStereo.Combinatorics.UniversalMolClarParityChart

/-! # Existence of a regular singleton fiber

For a C¹ self-map, singleton fibers dense in a nonempty open set
force a regular point there with the same singleton property.
The proof uses a local inverse and rank-nullity.
-/
namespace TetraStereo.Clar.Parity
open Metric Filter
open scoped Classical Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {F : E → E} {P : E → Prop} {U : Set E}

theorem dense_regular (c : ContDiff ℝ 1 F) (op : IsOpen U) (ne : U.Nonempty)
    (dense : ∀ x ∈ U, ∃ᶠ z in 𝓝 x, P z)
    (single : ∀ z ∈ U, P z → ∀ t ∈ U, F t = F z → t = z) :
    ∃ z ∈ U, P z ∧ ∃ A : E ≃L[ℝ] E, HasFDerivAt F A.toContinuousLinearMap z := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨x,hx,top⟩ := maximal (F := F) ne
  let L := fderiv ℝ F x
  obtain ⟨B,b⟩ := generalized L
  have d := c.differentiable one_ne_zero
  obtain ⟨H,G,ch,lim,left,right⟩ := local_chart c (d x).hasFDerivAt b
  have base : ∀ᶠ y in 𝓝 (H x), G y ∈ U ∧ DifferentiableAt ℝ G y ∧
      H (G y) = y ∧ ∀ v, fderiv ℝ F (G y) (fderiv ℝ G y v) = 0 ↔ L v = 0 := by
    filter_upwards [lim.eventually (op.eventually_mem hx),
      eventually_eventually_nhds.mpr right] with y u e
    obtain ⟨g,h,_⟩ := e.self_of_nhds
    have f := chart_factor c g (L := L) (B := B) (e.mono fun _ m => m.2.2)
    exact ⟨u,g,h,kernel_chart (top _ u) f⟩
  by_contra fail
  apply dense x hx
  filter_upwards [op.eventually_mem hx,left,
    (ch.tendsto x).eventually (eventually_eventually_nhds.mpr base)] with z hz e near
  intro p
  apply fail
  refine ⟨z,hz,p,?_⟩
  obtain ⟨A,a⟩ : ∃ A : E ≃L[ℝ] E, fderiv ℝ F (G (H z)) = A.toContinuousLinearMap := by
    apply regular_of_comp (N := fderiv ℝ G (H z))
    intro v eq
    have k := (near.self_of_nhds.2.2.2 v).mp eq
    apply flat (F := F ∘ G) (y := H z)
    · filter_upwards [near] with y hy
      intro q
      have t : G y = z := single z hz p _ hy.1 (by simpa [e] using q)
      exact hy.2.2.1.symm.trans (congrArg H t)
    · filter_upwards [near] with y hy
      exact ⟨_,(d (G y)).hasFDerivAt.comp y hy.2.1.hasFDerivAt,(hy.2.2.2 v).mpr k⟩
  rw [e] at a
  exact ⟨A,a ▸ (d z).hasFDerivAt⟩

assert_kernel_only dense_regular
end
end TetraStereo.Clar.Parity
