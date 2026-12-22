import TetraStereo.Engine.RingRotorSplitWidthObstruction

/-! # Unbounded diffusive excursions without an iterated logarithm law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

theorem WalkLaw.crosses (h : WalkLaw μ X K) (c : ℝ) :
    μ (bounded X (fun n => c * √n)) = 0 := by
  rcases bounded_01 h.meas h.independent (fun n => c * √n) with hh|hh
  · exact hh
  have hm : MeasurableSet (bounded X (fun n => c * √n)) :=
    (limsup_le_iSup.trans (iSup_le fun i => (h.meas i).comap_le)) _ (bounded_tail _ _)
  have he := (mem_ae_iff_prob_eq_one hm).mpr hh
  have hv := h.positive
  obtain ⟨t,ht⟩ := exists_gt (max 0 (8*(c+1)/variance (X 0) μ))
  have ht' : 0 < t := (le_max_left _ _).trans_lt ht
  have ha : t*(c+1) < t^2 * variance (X 0) μ /8 := by
    have hb := (div_lt_iff₀ hv).mp ((le_max_right _ _).trans_lt ht)
    nlinarith [mul_lt_mul_of_pos_left hb ht']
  let Y (n : ℕ) (ω : Ω) := exp (t/√n * walk X n ω)
  have hr (n : ℕ) : (fun ω => (Y n ω)^2) =
      (fun ω => exp ((2*t)/√n * walk X n ω)) := by
    ext ω
    unfold Y
    rw [sq,← exp_add]
    congr 1
    ring
  exfalso
  apply second_moment (Y := Y) (exp_pos _).le (exp_lt_exp.mpr ha)
    (exp_pos (coefficient K * (2*t)^2/2)) _ (fun n => (h.subG n).integrable_exp_mul _) _ (h.low t)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hr]
    exact h.high _ hn
  · filter_upwards [he] with ω hω
    obtain ⟨C,hC⟩ := hω
    have hh' : Tendsto (fun n : ℕ => √n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hC,hh'.eventually (eventually_ge_atTop C),eventually_gt_atTop 0] with n hx hc hn
    apply exp_le_exp.mpr
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < √(n:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left (hx.trans (add_le_add_left hc _)) ht'.le]
  · intro n
    unfold Y walk
    exact Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_fun_sum _ fun i _ => h.meas i))
  · intro n
    rw [hr]
    exact (h.subG n).integrable_exp_mul _

assert_kernel_only WalkLaw.crosses
end TetraStereo.Engine.RingSaddle.Width
