import TetraStereo.Engine.RingRotorSplitResponseMapping

/-! # A one-sided integral mapping theorem for varying inputs -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}
variable {Ω' E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x : ℕ → Ω → E} {x' : Ω' → E} {G : ℕ → Set Ω}

structure WeakInput (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x : ℕ → Ω → E) (x' : Ω' → E) (G : ℕ → Set Ω) : Prop where
  meas : ∀ n, AEMeasurable (x n) μ
  limiting : AEMeasurable x' ν
  convergence : Tendsto (β := ProbabilityMeasure E)
    (fun n => ⟨μ.map (x n), Measure.isProbabilityMeasure_map (meas n)⟩) atTop
    (𝓝 ⟨ν.map x', Measure.isProbabilityMeasure_map limiting⟩)
  good : ∀ n, ∀ᵐ w ∂μ, w ∈ G n

variable {Y : ℕ → Ω → ℝ} {Y' : Ω' → ℝ}

theorem WeakInput.tails (W : WeakInput μ ν x x' G)
    (hm : ∀ n, AEMeasurable (Y n) μ) (hm' : AEMeasurable Y' ν)
    (h : ∀ᵐ ω ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      (∀ i, w i ∈ G (n i)) →
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω)) →
      ∀ t < Y' ω, ∀ᶠ i in atTop, t < Y (n i) (w i)) (t : ℝ) :
    ν {ω | t < Y' ω} ≤ liminf (fun n => μ {ω | t < Y n ω}) atTop := by
  let A := fun n => G n ∩ Y n ⁻¹' (Ioi t)ᶜ
  have ha : limsup (fun n => μ (A n)) atTop ≤ ν (Y' ⁻¹' (Ioi t)ᶜ) := by
    apply Response.event_bound_ennreal W.meas W.limiting W.convergence
    filter_upwards [h] with ω ho
    intro n hn w ht hw hlt
    obtain ⟨i,hi⟩ := (ho n hn w (fun i => (hw i).1) ht t hlt).exists
    exact (hw i).2 hi
  haveI : ∀ n, IsProbabilityMeasure (μ.map (Y n)) :=
    fun n => Measure.isProbabilityMeasure_map (hm n)
  haveI : IsProbabilityMeasure (ν.map Y') := Measure.isProbabilityMeasure_map hm'
  have he : limsup (fun n => μ.map (Y n) (Ioi t)ᶜ) atTop ≤ ν.map Y' (Ioi t)ᶜ := by
    rw [Measure.map_apply_of_aemeasurable hm' measurableSet_Ioi.compl]
    apply le_trans _ ha
    refine limsup_le_limsup ?_
    filter_upwards with n
    rw [Measure.map_apply_of_aemeasurable (hm n) measurableSet_Ioi.compl]
    apply measure_mono_ae
    filter_upwards [W.good n] with ω hw using fun h' => ⟨hw,h'⟩
  have hx := le_measure_liminf_of_limsup_measure_compl_le measurableSet_Ioi he
  rw [Measure.map_apply_of_aemeasurable hm' measurableSet_Ioi] at hx
  exact hx.trans_eq (liminf_congr (Eventually.of_forall fun n =>
    Measure.map_apply_of_aemeasurable (hm n) measurableSet_Ioi))

theorem WeakInput.lower (W : WeakInput μ ν x x' G)
    (hm : ∀ n, AEMeasurable (Y n) μ) (hi : ∀ᶠ n in atTop, Integrable (Y n) μ)
    (hi' : Integrable Y' ν) (hp : ∀ n, 0 ≤ᵐ[μ] Y n) (hp' : 0 ≤ᵐ[ν] Y')
    (h : ∀ᵐ ω ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      (∀ i, w i ∈ G (n i)) →
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω)) →
      ∀ t < Y' ω, ∀ᶠ i in atTop, t < Y (n i) (w i))
    {b : ℝ} (hb : b < ∫ ω, Y' ω ∂ν) : ∀ᶠ n in atTop, b < ∫ ω, Y n ω ∂μ := by
  by_cases hb' : b < 0
  · exact Eventually.of_forall fun n => hb'.trans_le (integral_nonneg_of_ae (hp n))
  have hh : ENNReal.ofReal b < liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Y n ω) ∂μ) atTop := by
    refine lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt hb') |>.mpr hb) ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi' hp',lintegral_eq_lintegral_meas_lt ν hp'
      hi'.aemeasurable]
    simp_rw [fun n => lintegral_eq_lintegral_meas_lt μ (hp n) (hm n)]
    exact (lintegral_mono (W.tails hm hi'.aemeasurable h)).trans
      (lintegral_liminf_le (fun n => Antitone.measurable (fun _ _ hst =>
        measure_mono (fun _ hw => lt_of_le_of_lt hst hw))))
  filter_upwards [eventually_lt_of_lt_liminf hh,hi] with n hn hn'
  rw [← ofReal_integral_eq_lintegral_ofReal hn' (hp n)] at hn
  exact lt_of_not_ge fun e => hn.not_ge (ENNReal.ofReal_le_ofReal e)

assert_kernel_only WeakInput.lower

end TetraStereo.Engine.RingSaddle.Depth
