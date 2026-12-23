import TetraStereo.Engine.RingRotorSplitMatrixCentralTail

/-! # Tightness of any fixed number of disjoint standardized blocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K : ℝ}

namespace WalkLaw

theorem block_compact (h : WalkLaw μ X K) (m : ℕ) :
    IsCompact (closure (range (h.blockLaw m))) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have ha : Tendsto (fun r : ℝ => ENNReal.ofReal (1/r^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)) :
      Tendsto (fun r : ℝ => 1/r^2) atTop (𝓝 0))
  have hb : Tendsto (fun r : ℝ => ∑ _ : Fin m, ENNReal.ofReal (1/r^2)) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum (Finset.univ : Finset (Fin m)) (fun _ _ => ha))
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop 0).and (hb.eventually (gt_mem_nhds hε))).exists
  refine ⟨univ.pi (fun _ : Fin m => Icc (-R) R),isCompact_univ_pi (fun _ => isCompact_Icc),?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  have he : (univ.pi fun _ : Fin m => Icc (-R) R)ᶜ ⊆ ⋃ j : Fin m, {x | R ≤ |x j|} := by
    intro x hx
    simp only [mem_compl_iff,mem_univ_pi,mem_Icc,← abs_le] at hx
    push Not at hx
    obtain ⟨j,hj⟩ := hx
    exact mem_iUnion.mpr ⟨j,hj.le⟩
  refine (measure_mono he).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  exact (Finset.sum_le_sum (fun j _ => h.block_tail m n j hR)).trans hr.le

assert_kernel_only block_compact
end WalkLaw
end TetraStereo.Engine.RingSaddle.Width
