import TetraStereo.Engine.RingRotorSplitBiasNewPExtend

/-! # A measurable continuous modification with pointwise agreement -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary.RegularPath

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}

local instance regularPathMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance regularPathBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

open Classical in
def version (X : ℝ → Ω → ℝ) (ω : Ω) : C(ℝ,ℝ) :=
  if h : ω ∈ good X then
    ⟨ratEmbed.extend (fun q => X q ω),ratEmbed.continuous_extend (extend_limit h)⟩
  else 0

omit [MeasurableSpace Ω] in
theorem at_rat {ω : Ω} (h : ω ∈ good X) (q : ℚ) :
    version X ω q = X q ω := by
  rw [version,dif_pos h]
  exact ratEmbed.extend_eq' (extend_limit h) q

theorem Control.version_meas (h : Control μ X) : Measurable (version X) := by
  let sample (f : C(ℝ,ℝ)) (q : ℚ) := f q
  have he : MeasurableEmbedding sample := by
    have hm : Measurable sample := measurable_pi_lambda _ fun q =>
      (continuous_eval_const (q:ℝ)).measurable
    apply hm.measurableEmbedding
    intro f g hfg
    apply DFunLike.coe_injective
    apply Continuous.ext_on Rat.denseRange_cast f.continuous g.continuous
    rintro _ ⟨q,rfl⟩
    exact congrFun hfg q
  apply he.measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro q
  have eq : (fun ω => sample (version X ω) q) = (good X).indicator (X q) := by
    ext ω
    by_cases h' : ω ∈ good X
    · exact (at_rat h' q).trans (Set.indicator_of_mem h' _).symm
    simp [sample,version,h']
  change Measurable (fun ω => sample (version X ω) q)
  rw [eq]
  exact (h.meas _).indicator h.good_meas

theorem Control.version_eval (h : Control μ X) (s : ℝ) :
    (fun ω => version X ω s) =ᵐ[μ] X s := by
  haveI := ratEmbed.comap_nhds_neBot
  obtain ⟨q,hq⟩ := exists_seq_tendsto (comap ((↑) : ℚ → ℝ) (𝓝 s))
  have hq' : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 s) := tendsto_comap_iff.mp hq
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal ((X (q n) ω - X s ω)^2)
  let g (ω : Ω) := ENNReal.ofReal ((version X ω s - X s ω)^2)
  have hm (n) : Measurable (f n) := (((h.meas _).sub (h.meas _)).pow_const _).ennreal_ofReal
  have hg : Measurable g := ((((continuous_eval_const s).measurable.comp
    h.version_meas).sub (h.meas _)).pow_const _).ennreal_ofReal
  have ht : Tendsto (fun n => ∫⁻ ω, f n ω ∂μ) atTop (𝓝 0) := by
    have hl : Tendsto (fun n => ENNReal.ofReal (((q n:ℝ)-s)^2)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((hq'.sub_const s).pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) ?_
    intro n
    exact (ofReal_integral_eq_lintegral_ofReal (h.paid s (q n))
      (Eventually.of_forall fun _ => sq_nonneg _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (h.bound s (q n)))
  have he : (∫⁻ ω, g ω ∂μ) = 0 := by
    have hl := lintegral_liminf_le (μ := μ) hm
    rw [ht.liminf_eq] at hl
    refine le_antisymm ((le_of_eq (lintegral_congr_ae ?_)).trans hl) bot_le
    filter_upwards [h.good_ae] with ω hw
    have hv := ((version X ω).continuous.continuousAt.tendsto.comp hq').sub_const (X s ω)
    have ht' := ENNReal.tendsto_ofReal (hv.pow 2)
    simp only [Function.comp_def,at_rat hw] at ht'
    exact ht'.liminf_eq.symm
  filter_upwards [(lintegral_eq_zero_iff hg).mp he] with ω hw
  change ENNReal.ofReal ((version X ω s - X s ω)^2) = 0 at hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (ENNReal.ofReal_eq_zero.mp hw) (sq_nonneg _)))

assert_kernel_only Control.version_meas
assert_kernel_only Control.version_eval
end TetraStereo.Engine.RingSaddle.Vary.RegularPath
