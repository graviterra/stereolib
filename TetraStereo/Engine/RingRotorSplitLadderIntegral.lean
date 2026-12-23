import TetraStereo.Engine.RingRotorSplitLadderAngular

/-! # A crossing integral without a finite rank hypothesis -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral
open Inverse Arc
open TetraStereo.Engine.RingSaddle.Profile (energy slope Admissible energy_analytic)
open TetraStereo.Engine.RingSaddle.Profile.Block (angular angular_cont)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace ScoreCurve
variable (E : ScoreCurve μ)
open Mesh
variable {s t : ℝ}

def mesh_prob (s t : ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1),
  E.odds (node s t n i) (node s t n (i+1))

theorem mesh_limit [IsProbabilityMeasure μ] (h : s < t) :
    Tendsto (E.mesh_prob s t) atTop (𝓝 (E.primitive s t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := sub_pos.mpr h
  let r := ε / 2 / (t-s)
  obtain ⟨δ,hδ,hd⟩ := E.mesh_tol s t (show 0 < r by unfold r; positivity)
  filter_upwards [(fine s t).eventually (gt_mem_nhds hδ)] with n hn
  let a := node s t n
  let f := fun i => E.primitive s (a i)
  have hb : ∑ i ∈ Finset.range (n+1), (f (i+1) - f i) = E.primitive s t := by
    rw [Finset.sum_range_sub]
    simp [f,a,primitive]
  have hg : ∑ i ∈ Finset.range (n+1), (a (i+1) - a i) = t-s := by
    rw [Finset.sum_range_sub]
    simp [a]
  rw [Real.dist_eq,mesh_prob,← hb,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun i => r * (a (i+1)-a i)) ?_) ?_
  · intro i hi
    have hl : i+1 ≤ n+1 := Finset.mem_range.mp hi
    exact hd _ _ (by simpa using (Mesh.mono h n).monotone (Nat.zero_le i))
      (Mesh.mono h n (Nat.lt_succ_self i)) (by simpa using (Mesh.mono h n).monotone hl)
      (by rw [step]; exact le_of_lt hn)
  · rw [← Finset.mul_sum,hg,show r*(t-s) = ε/2 from div_mul_cancel₀ _ hp.ne']
    exact half_lt_self hε

assert_kernel_only mesh_limit

def flips (s t : ℝ) (n : ℕ) (w : Ω) : ℝ≥0∞ :=
  ((edges (fun x => E.Z x w) s t n).card : ℝ≥0∞)

def event (s t : ℝ) (n i : ℕ) :=
  {w | E.Z (node s t n i) w * E.Z (node s t n (i+1)) w < 0}

lemma event_meas (s t : ℝ) (n i : ℕ) : MeasurableSet (E.event s t n i) :=
  measurableSet_lt ((E.measurable_Z _).mul (E.measurable_Z _)) measurable_const

lemma flips_sum (s t : ℝ) (n : ℕ) :
    E.flips s t n = fun w => ∑ i ∈ Finset.range (n+1),
      (E.event s t n i).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  funext w
  simp only [Set.indicator, event, mem_setOf_eq, Finset.sum_boole, flips, edges]

lemma flips_meas (s t : ℝ) (n : ℕ) : Measurable (E.flips s t n) := by
  rw [E.flips_sum]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (E.event_meas _ _ _ _)

lemma flips_mean [IsProbabilityMeasure μ] (s t : ℝ) (n : ℕ) :
    ∫⁻ w, E.flips s t n w ∂μ = ENNReal.ofReal (E.mesh_prob s t n) := by
  rw [E.flips_sum, lintegral_finset_sum _ (fun i _ =>
    measurable_const.indicator (E.event_meas s t n i)),mesh_prob]
  unfold odds
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact lintegral_indicator_one (E.event_meas s t n i)

assert_kernel_only flips_mean

def zeroCount (s t : ℝ) (w : Ω) := roots (fun x => E.Z x w) s t

theorem count_ae (h : s < t) :
    E.zeroCount s t =ᵐ[μ] fun w => liminf (fun n => E.flips s t n w) atTop := by
  have hn : ∀ᵐ w ∂μ, ∀ n i, E.Z (node s t n i) w ≠ 0 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => E.zero _
  filter_upwards [hn,E.both] with w hw hh
  exact count_limit (E.Z_continuous w) hh h hw

theorem count_meas (h : s < t) : AEMeasurable (E.zeroCount s t) μ :=
  (Measurable.liminf (E.flips_meas s t)).aemeasurable.congr (E.count_ae h).symm

theorem rice [IsProbabilityMeasure μ] (h : s < t) :
    ∫⁻ w, E.zeroCount s t w ∂μ =
      ENNReal.ofReal (∫ x in s..t, E.pace x) := by
  have hm : Tendsto (fun n => ∫⁻ w, E.flips s t n w ∂μ) atTop
      (𝓝 (ENNReal.ofReal (E.primitive s t))) := by
    simp only [E.flips_mean]
    exact ENNReal.tendsto_ofReal (E.mesh_limit h)
  apply le_antisymm
  · rw [lintegral_congr_ae (E.count_ae h)]
    exact (lintegral_liminf_le (E.flips_meas s t)).trans hm.liminf_eq.le
  · exact le_of_tendsto hm (Eventually.of_forall fun n =>
      lintegral_mono fun w => sampling_lower (E.Z_continuous w) h n)

theorem count_finite [IsProbabilityMeasure μ] (h : s < t) :
    ∀ᵐ w ∂μ, E.zeroCount s t w < ⊤ :=
  ae_lt_top' (E.count_meas h) (by rw [E.rice h]; exact ENNReal.ofReal_ne_top)

assert_kernel_only rice
assert_kernel_only count_finite
end ScoreCurve
end TetraStereo.Engine.RingSaddle.Spectral
