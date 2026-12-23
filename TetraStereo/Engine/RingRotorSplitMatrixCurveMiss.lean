import TetraStereo.Engine.RingRotorSplitMatrixCurvePace
import TetraStereo.Engine.RingRotorSplitCaptureCost

/-! # Explicit bound on excess zeros for both finite and infinite clocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches align slope logistic)
open TetraStereo.Engine.RingSaddle.Profile.Block (angular)
open Experiment (idealPace logistic_pace ideal_integral ideal_cont)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (E : ScoreCurve μ)
  {l r c m ε τ : ℝ} {up : Bool}

variable [IsProbabilityMeasure μ]

def misses (l r : ℝ) :=
  {ω | (if E.Z l ω * E.Z r ω < 0 then (1:ℝ≥0∞) else 0) < E.zeroCount l r ω}

theorem misses_le (h : l < r) :
    μ.real (E.misses l r) ≤ (∫ t in l..r, E.pace t) - arccos (E.covariance l r)/π := by
  let a := fun _ : Unit => l
  let b := fun _ : Unit => r
  have p : Probes l r a b := ⟨fun _ => h,fun _ => Set.Subset.rfl,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hm : NullMeasurableSet (E.shortfall l r a b) μ :=
    nullMeasurableSet_lt (E.tally_meas a b).aemeasurable (E.count_meas h)
  have hc : E.misses l r = E.shortfall l r a b := by
    ext ω
    change _ ↔ E.tally a b ω < _
    simp only [misses,mem_setOf_eq,tally_eq,Fintype.sum_unique,Set.indicator,disagrees,a,b]
  have hb : ENNReal.ofReal (∑ i, arccos (E.covariance (a i) (b i)) / π) +
      μ (E.shortfall l r a b) ≤ ENNReal.ofReal (∫ x in l..r, E.pace x) := by
    rw [← E.rice h,← E.tally_mean,← lintegral_indicator_one₀ hm,
      ← lintegral_add_left (E.tally_meas a b)]
    exact lintegral_mono (E.cost p)
  have hn : 0 ≤ ∫ x in l..r, E.pace x :=
    intervalIntegral.integral_nonneg h.le (fun _ _ => div_nonneg (sqrt_nonneg _) pi_pos.le)
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [Fintype.sum_unique,ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal hn,ENNReal.toReal_ofReal (div_nonneg (arccos_nonneg _) pi_pos.le)] at hi
  rw [hc]
  exact le_sub_iff_add_le'.mpr hi

theorem endpoint_bound (h : l < r) (hc : Matches E.K up c m l r ε)
    (ht : ∀ x ∈ Icc l r, |align up (Profile.slope E.K) x - logistic c x| ≤ τ) :
    μ.real (E.misses l r) ≤
      ((r-l)*√τ + arcsin (min 1 (exp (l-c) + exp (c-r) + (exp (2*ε)-1))))/π := by
  have h₁ := (abs_le.mp (E.certificate_covariance hc
    (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le))).2
  have h₂ := kernel_pair (l-c) (r-c)
  rw [neg_sub] at h₂
  have h₃ : E.covariance l r ≤ min 1 (exp (l-c) + exp (c-r) + (exp (2*ε)-1)) :=
    le_min (E.covariance_abs l r).2 (by linarith only [h₁,h₂])
  have ha := div_le_div_of_nonneg_right (arcsin_le_arcsin h₃) pi_pos.le
  have hj := E.misses_le h
  have hπ : π/2/π = 1/2 := by field_simp
  rw [arccos_eq_pi_div_two_sub_arcsin,sub_div,hπ] at hj
  rw [add_div,mul_div_assoc]
  linarith only [ha,hj,E.pace_tolerance h ht]

assert_kernel_only misses_le
assert_kernel_only endpoint_bound
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
