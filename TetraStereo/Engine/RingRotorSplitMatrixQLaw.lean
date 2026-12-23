import TetraStereo.Engine.RingRotorSplitMatrixQLimit

/-! # Simultaneous Brownian increment and past laws on all rational times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
open Grid

theorem rational_law :
    ∃ μ : Measure (ℚ → ℝ), IsProbabilityMeasure μ ∧
      (∀ q : ℚ, q ≤ 0 → ∀ᵐ ω ∂μ, ω q = 0) ∧
      (∀ s t : ℚ, 0 ≤ s → s ≤ t → μ.map (fun ω => ω t - ω s) =
        gaussianReal 0 ((t : ℝ) - (s : ℝ)).toNNReal) ∧
      (∀ s t : ℚ, 0 ≤ s → s ≤ t → IndepFun (fun ω (r : Iic s) => ω r.val)
        (fun ω => ω t - ω s) μ) := by
  obtain ⟨μ,_,g,hg,ht⟩ := Grid.compact.isSeqCompact
    (fun n => subset_closure (mem_range_self (f := law) n))
  refine ⟨μ,inferInstance,?_,?_,?_⟩
  · intro q hq
    have hz : (μ : Measure (ℚ → ℝ)).map (Function.eval q) = Measure.dirac 0 := by
      refine eventual_law ht (continuous_apply q) (Eventually.of_forall fun n => ?_)
      simp [marginal, node_zero hq, gaussianReal_zero_var]
    have ha : ∀ᵐ z ∂(μ : Measure (ℚ → ℝ)).map (Function.eval q), z = 0 := by simp [hz]
    exact ae_of_ae_map (measurable_pi_apply q).aemeasurable ha
  · intro s t hs hst
    refine eventual_law ht (by fun_prop) ?_
    filter_upwards [hg.tendsto_atTop.eventually (eventually_ge_atTop s.den),
      hg.tendsto_atTop.eventually (eventually_ge_atTop t.den)] with n hn hm
    exact increment hs hn hst hm
  · intro s t hs hst
    refine factor ht (by fun_prop) (by fun_prop) ?_
    filter_upwards [hg.tendsto_atTop.eventually (eventually_ge_atTop s.den),
      hg.tendsto_atTop.eventually (eventually_ge_atTop t.den)] with n hn hm
    exact independent hs hn hst hm

assert_kernel_only rational_law
end TetraStereo.Engine.RingSaddle.Wiener
