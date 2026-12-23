import TetraStereo.Engine.RingRotorSplitMatrixQStep

/-! # Compactness of padded Gaussian grids on the full rational product -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Grid

theorem marginal_tight (q : ℚ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ n : ℕ,
      (law n : Measure (ℚ → ℝ)) (Function.eval q ⁻¹' Kᶜ) ≤ ε := by
  obtain ⟨A,hA,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := gaussianReal 0 (q : ℝ).toNNReal)) ε hε
  refine ⟨insert 0 A,hA.insert _,fun n => ?_⟩
  rw [← Measure.map_apply (measurable_pi_apply q) (hA.insert _).measurableSet.compl,
    marginal]
  by_cases h : 0 ≤ q ∧ q.den ≤ n
  · rw [at_node h.1 h.2]
    exact (measure_mono (compl_subset_compl.mpr (subset_insert _ _))).trans
      (hb _ (mem_singleton _))
  · simp [node,h,gaussianReal_zero_var]

theorem compact : IsCompact (closure (range law)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℚ
  choose K hK hm using fun q => marginal_tight q (hδ q)
  refine ⟨univ.pi K,isCompact_univ_pi hK,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  have he : (univ.pi K)ᶜ ⊆ ⋃ q : ℚ, Function.eval q ⁻¹' (K q)ᶜ := by
    intro x hx
    simp only [mem_compl_iff,mem_univ_pi] at hx
    push Not at hx
    obtain ⟨q,hq⟩ := hx
    exact mem_iUnion.mpr ⟨q,hq⟩
  exact (measure_mono he).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (fun q => hm q n)).trans hb.le))

assert_kernel_only marginal_tight
assert_kernel_only compact

end Grid
end TetraStereo.Engine.RingSaddle.Wiener
