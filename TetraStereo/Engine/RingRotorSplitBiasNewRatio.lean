import TetraStereo.Engine.RingRotorSplitBiasNewEquivalent
import Mathlib.Probability.Martingale.Convergence

/-! # Recovering full-curve likelihoods from increasing finite windows -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath
variable [IsProbabilityMeasure μ] {x y : ℝ} {A : Set BrownianPath}

theorem entire_comap : entireCurve = MeasurableSpace.comap rangeCurve inferInstance := by
  refine le_antisymm (entireCurve_le.mpr ?_) rangeCurve_meas.comap_le
  intro c hc
  exact (measurable_pi_apply (⟨c,hc⟩ : Ioi (0:ℝ))).comp (comap_measurable rangeCurve)

def horizon (n : ℕ) : ℝ := n+1
theorem horizon_pos (n : ℕ) : 0 < horizon n := by unfold horizon; positivity

theorem horizon_limit : Tendsto horizon atTop atTop :=
  tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
    tendsto_natCast_atTop_atTop

def Process.windows (P : Process μ ℱ B) :
    Filtration ℕ (inferInstanceAs (MeasurableSpace BrownianPath)) where
  seq n := curveData atTime (horizon n)
  mono' i j hij := window_sub (by unfold horizon; gcongr)
  le' n := (P.canonical.curve_le_history _).trans (P.canonical.history_sub _)

omit [IsProbabilityMeasure μ] in
theorem Process.windows_all (P : Process μ ℱ B) : (⨆ n, P.windows n) = entireCurve := by
  refine le_antisymm (iSup_le fun n E hE =>
    MeasurableSpace.measurableSet_generateFrom ⟨horizon n,horizon_pos n,hE⟩)
    (MeasurableSpace.generateFrom_le ?_)
  rintro E ⟨c,_,hE⟩
  obtain ⟨n,hn⟩ := (horizon_limit.eventually (eventually_ge_atTop c)).exists
  exact (le_iSup P.windows n : P.windows n ≤ _) E (window_sub hn _ hE)

def Process.ratio (P : Process μ ℱ B) (x y : ℝ) (ω : BrownianPath) :=
  ((P.curveLaw y).rnDeriv (P.curveLaw x) (rangeCurve ω)).toReal

theorem Process.ratio_pos (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    ∀ᵐ ω ∂P.law x, 0 < P.ratio x y ω := by
  have hh := (Measure.rnDeriv_pos' (P.curve_ac hy hx)).and
    (Measure.rnDeriv_lt_top (P.curveLaw y) (P.curveLaw x))
  filter_upwards [ae_of_ae_map (rangeCurve_meas.mono P.whole_sub le_rfl).aemeasurable hh]
    with ω hw
  exact ENNReal.toReal_pos hw.1.ne' hw.2.ne

theorem Process.ratio_mass (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    (hA : MeasurableSet[entireCurve] A) :
    (∫ ω in A, P.ratio x y ω ∂P.law x) = (P.law y).real A := by
  rw [entire_comap] at hA
  obtain ⟨S,hS,rfl⟩ := hA
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  have h := P.curve_ac hx hy
  unfold ratio
  rw [← setIntegral_map hS
    (Measure.measurable_rnDeriv (P.curveLaw y) (P.curveLaw x)).ennreal_toReal.aestronglyMeasurable
    hm.aemeasurable]
  change (∫ w in S, ((P.curveLaw y).rnDeriv (P.curveLaw x) w).toReal ∂P.curveLaw x) = _
  rw [integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
    (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)), ← withDensity_apply _ hS,
    Measure.withDensity_rnDeriv_eq _ _ h,curveLaw,Measure.map_apply hm hS,measureReal_def]

theorem Process.ratio_limit (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    {f : ℕ → BrownianPath → ℝ}
    (hm : ∀ n, Measurable[P.windows n] (f n))
    (h : ∀ n A, MeasurableSet[P.windows n] A →
      (∫ ω in A, f n ω ∂P.law x) = (P.law y).real A) :
    ∀ᵐ ω ∂P.law x, Tendsto (fun n => f n ω) atTop (𝓝 (P.ratio x y ω)) := by
  have hi (n) : Integrable (f n) (P.law x) := by
    have he := h n univ MeasurableSet.univ
    rw [probReal_univ,setIntegral_univ] at he
    exact Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  have hr : Integrable (P.ratio x y) (P.law x) := by
    have he := P.ratio_mass hx hy MeasurableSet.univ
    rw [probReal_univ,setIntegral_univ] at he
    exact Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  have hall (n : ℕ) : f n =ᵐ[P.law x] (P.law x)[P.ratio x y | P.windows n] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (P.windows.le n) hr
      (fun _ _ _ => (hi n).integrableOn) _ (hm n).stronglyMeasurable.aestronglyMeasurable
    intro U hU _
    exact (h n U hU).trans (P.ratio_mass hx hy (MeasurableSpace.measurableSet_generateFrom
      ⟨horizon n,horizon_pos n,hU⟩)).symm
  have hl := hr.tendsto_ae_condExp (ℱ := P.windows) (by
    rw [P.windows_all]
    exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp rangeCurve_meas).stronglyMeasurable)
  filter_upwards [hl, ae_all_iff.mpr hall] with ω hw he
  exact hw.congr' (Eventually.of_forall fun n => (he n).symm)

assert_kernel_only Process.ratio_pos
assert_kernel_only Process.ratio_limit
end TetraStereo.Engine.RingSaddle.Wiener
