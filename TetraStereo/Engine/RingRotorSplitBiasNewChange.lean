import TetraStereo.Engine.RingRotorSplitBiasNewRatio

/-! # Density ratios relative to a noncentered reference -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
private theorem change_density {ν : Measure Ω} {M : MeasurableSpace Ω} [IsProbabilityMeasure ν]
    (hle : M ≤ m) {g : Ω → ℝ} (hg : Measurable[M] g)
    (hi : Integrable g μ) (hp : ∀ᵐ ω ∂μ, 0 < g ω)
    (hν : ∀ A, MeasurableSet[M] A → ν.real A = ∫ ω in A, g ω ∂μ)
    {f : Ω → ℝ} (hf : Measurable[M] f) :
    (∫ ω, f ω ∂ν) = ∫ ω, g ω * f ω ∂μ := by
  letI : MeasurableSpace Ω := m
  have h := hf.mono hle le_rfl
  let ρ := μ.withDensity (fun ω => ENNReal.ofReal (g ω))
  have he : ν.map f = ρ.map f := by
    ext S hS
    rw [Measure.map_apply h hS,Measure.map_apply h hS,← ofReal_measureReal
      (μ := ν) (s := f ⁻¹' S),hν _ (hf hS),ofReal_integral_eq_lintegral_ofReal
      hi.integrableOn (ae_restrict_of_ae (hp.mono fun _ hw => hw.le))]
    exact (withDensity_apply _ (h hS)).symm
  have hh := congrArg (fun τ : Measure ℝ => ∫ y, y ∂τ) he
  dsimp only at hh
  rw [integral_map h.aemeasurable (by fun_prop),integral_map h.aemeasurable (by fun_prop)] at hh
  rw [hh,integral_withDensity_eq_integral_toReal_smul
    (hg.mono hle le_rfl).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with ω hw
  rw [smul_eq_mul,ENNReal.toReal_ofReal hw.le]

variable [IsProbabilityMeasure μ] {x y c : ℝ}

theorem Process.scaled_version (P : Process μ ℱ B) (hc : 0 < c) (hx : 0 < x) :
    ∃ g : BrownianPath → ℝ, Measurable[curveData atTime c] g ∧ Integrable g (P.law 0) ∧
      (∀ k, ∀ᵐ ω ∂P.law k, g ω = x * scaled c x ω) ∧
      (∀ᵐ ω ∂P.law 0, 0 < g ω) ∧
      ∀ A : Set BrownianPath, MeasurableSet[curveData atTime c] A →
        (P.law x).real A = ∫ ω in A, g ω ∂P.law 0 := by
  obtain ⟨g,hg,hi,hf,h⟩ := P.drift_density hc hx.ne'
  refine ⟨g,hg,hi,?_,hf.mono (fun _ hw => hw.1),h⟩
  intro k
  have Q := P.canonical
  have hv : Measurable[Q.history c] (location atTime c) :=
    fun _ ha => ⟨Q.value_meas c ha,(Q.seen_value (Q.range_stop c)).known (Q.range_stop c) ha⟩
  have hm : Measurable[Q.history c] (scaled c x) := by
    have hl := (lap_rates_meas 0 (show 0 < x^2/2 by positivity)).comp (Q.restart hc).meas
    exact (((measurable_const.mul (measurable_const.mul (hv.sub_const c)).exp).mul hl).div_const _)
  apply P.drift_ae hc.le k (measurableSet_eq_fun (hg.mono (Q.curve_le_history _) le_rfl)
    (measurable_const.mul hm))
  filter_upwards [hf,Q.lap_turns hc] with ω hw hb
  rw [hw.2,scaled,likelihoodScale_eq hx hc,hb _ (by positivity) 0,rangeFactor_zero,one_mul,
    show 2*(x^2/2) = x^2 by ring,sqrt_sq_eq_abs,abs_of_pos hx,rangeFactor_of_pos hx hc]
  field_simp

theorem Process.change_version (P : Process μ ℱ B) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    ∃ f : BrownianPath → ℝ, Measurable[curveData atTime c] f ∧
      (∀ᵐ ω ∂P.law x, f ω = y * scaled c y ω / (x * scaled c x ω)) ∧
      ∀ A : Set BrownianPath, MeasurableSet[curveData atTime c] A →
        (∫ ω in A, f ω ∂P.law x) = (P.law y).real A := by
  obtain ⟨g,hg,hi,he,hp,h⟩ := P.scaled_version hc hx
  obtain ⟨u,hu,_,hu',_,h'⟩ := P.scaled_version hc hy
  refine ⟨fun ω => u ω / g ω,hu.div hg,?_,?_⟩
  · filter_upwards [he x,hu' x] with ω hw hw'
    rw [hw,hw']
  intro A hA
  have hle := (P.canonical.curve_le_history c).trans (P.canonical.history_sub _)
  rw [h' _ hA,← integral_indicator (hle _ hA),← integral_indicator (hle _ hA),
    change_density (ν := P.law x) hle hg hi hp h ((hu.div hg).indicator hA)]
  apply integral_congr_ae
  filter_upwards [hp] with ω hw
  by_cases ha : ω ∈ A
  · simp only [indicator_of_mem ha]
    field_simp
  simp [ha]

theorem Process.scaled_limit (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    ∀ᵐ ω ∂P.law x, Tendsto (fun n => y * scaled (horizon n) y ω /
      (x * scaled (horizon n) x ω)) atTop (𝓝 (P.ratio x y ω)) := by
  choose f hm he h using fun n => P.change_version (horizon_pos n) hx hy
  filter_upwards [P.ratio_limit hx hy hm h,ae_all_iff.mpr he] with ω hw hf
  exact hw.congr' (Eventually.of_forall hf)

assert_kernel_only Process.scaled_limit
end TetraStereo.Engine.RingSaddle.Wiener
