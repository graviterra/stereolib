import TetraStereo.Combinatorics.UniversalMolClarParityDensity

/-! # Every isolated fiber point of maximal rank is regular -/
namespace TetraStereo.Clar.Parity
open Filter
open scoped Classical Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem maximal_regular {F : E → E} {x : E} (c : ContDiff ℝ 1 F)
    (top : ∀ z, dimOut (fderiv ℝ F z) ≤ dimOut (fderiv ℝ F x))
    (single : ∀ᶠ z in 𝓝 x, F z = F x → z = x) :
    ∃ A : E ≃L[ℝ] E, HasFDerivAt F A.toContinuousLinearMap x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := fderiv ℝ F x
  obtain ⟨B,b⟩ := generalized L
  have d := c.differentiable one_ne_zero
  obtain ⟨H,G,_,lim,left,right⟩ := local_chart c (d x).hasFDerivAt b
  have e := left.self_of_nhds
  have u : ∀ᶠ y in 𝓝 (H x), (F ∘ G) y = (F ∘ G) (H x) → y = H x := by
    filter_upwards [lim.eventually single,right] with y q g
    intro p
    have t : G y = x := q (by simpa [e] using p)
    exact g.2.1.symm.trans (congrArg H t)
  have inj (v) (k : L v = 0) : v = 0 := by
    apply flat u
    filter_upwards [eventually_eventually_nhds.mpr right] with y a
    have j := a.self_of_nhds.1
    have f := chart_factor c j (L := L) (B := B) (a.mono fun _ m => m.2.2)
    exact ⟨_,(d _).hasFDerivAt.comp y j.hasFDerivAt,(kernel_chart (top _) f v).mpr k⟩
  obtain ⟨A,h⟩ := regular_of_comp (M := L) (N := ContinuousLinearMap.id ℝ E) inj
  exact ⟨A,h ▸ (d x).hasFDerivAt⟩

assert_kernel_only maximal_regular
end
end TetraStereo.Clar.Parity
