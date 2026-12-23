import TetraStereo.Engine.RingRotorSplitResponseMapping

/-! # Extended mapping from laws varying with the observation horizon -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor

open TopologicalSpace
variable {Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [FirstCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure E} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {Z : E → F} {G : ℕ → ℕ → Set Ω}

/-- Input and output may use a different probability law on each row.
The admissible approximations need only have high outer probability
of success at each fixed accuracy. -/
theorem from_panel (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n)) (hz : Measurable Z)
    (hl : Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨(μ n).map (X n), Measure.isProbabilityMeasure_map (hx n).aemeasurable⟩)
      atTop (𝓝 ⟨ν,inferInstance⟩))
    (ha : ∀ n, Antitone (fun j => G j n))
    (hg : ∀ j, Tendsto (fun n => μ n (G j n)ᶜ) atTop (𝓝 0))
    (h : ∀ᵐ x ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      (∀ i, w i ∈ G i (n i)) → Tendsto (fun i => X (n i) (w i)) atTop (𝓝 x) →
      Tendsto (fun i => Y (n i) (w i)) atTop (𝓝 (Z x))) :
    Tendsto (β := ProbabilityMeasure F)
      (fun n => ⟨(μ n).map (Y n), Measure.isProbabilityMeasure_map (hy n).aemeasurable⟩)
      atTop (𝓝 ⟨ν.map Z,Measure.isProbabilityMeasure_map hz.aemeasurable⟩) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro S hs
  let D (j : ℕ) := closure {x | ∃ n ≥ j, ∃ w ∈ G j n, Y n w ∈ S ∧ X n w = x}
  have hd (j) : IsClosed (D j) := isClosed_closure
  have hd' : Antitone D := by
    intro i j hij
    apply closure_mono
    rintro _ ⟨n,hn,w,hw,hz,rfl⟩
    exact ⟨n,hij.trans hn,w,ha n hij hw,hz,rfl⟩
  simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.map_apply hz hs.measurableSet]
  have hu : ν (⋂ j, D j) ≤ ν (Z ⁻¹' S) := by
    apply measure_mono_ae
    filter_upwards [h] with x hx
    intro hx'
    obtain ⟨U,hU⟩ := (𝓝 x).exists_antitone_basis
    have he (i) : ∃ n ≥ i, ∃ w ∈ G i n, Y n w ∈ S ∧ X n w ∈ U i := by
      obtain ⟨y,hy,n,hn,w,hw,hs,rfl⟩ :=
        mem_closure_iff_nhds.mp (mem_iInter.mp hx' i) (U i) (hU.mem i)
      exact ⟨n,hn,w,hw,hs,hy⟩
    choose n hn w hw hs' hx'' using he
    exact hs.mem_of_tendsto (hx n (tendsto_atTop_mono hn tendsto_id) w hw (hU.tendsto hx''))
      (Eventually.of_forall hs')
  apply le_trans _ hu
  rw [hd'.measure_iInter (fun j => (hd j).measurableSet.nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  apply le_iInf
  intro j
  have he : ∀ᶠ n in atTop, (μ n).map (Y n) S ≤
      (μ n).map (X n) (D j) + μ n (G j n)ᶜ := by
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [Measure.map_apply (hy n) hs.measurableSet, Measure.map_apply (hx n) (hd j).measurableSet]
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro w hw
    exact or_iff_not_imp_right.mpr fun hh => subset_closure ⟨n,hn,w,not_not.mp hh,hw,rfl⟩
  exact (limsup_le_limsup he).trans ((ENNReal.limsup_add_of_right_tendsto_zero
    (hg j) (fun n => (μ n).map (X n) (D j))).le.trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl (hd j)))

assert_kernel_only from_panel
end TetraStereo.Engine.RingSaddle.Vary.Anchor
