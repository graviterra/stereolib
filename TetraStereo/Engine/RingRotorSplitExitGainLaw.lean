import TetraStereo.Engine.RingRotorSplitExitGainSupport

/-!
# Gain survival at every continuity point of the limiting probability law

All horizons use precisely the same schedule for the two information terms.
The endpoint masses are properties of the limit only.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {a c K v t : ℝ}

theorem gainLaw_null (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ u ∈ s, u ∉ Icc (0:ℝ) 1) : (gainLaw c).real s = 0 := by
  have h₀ : (0:ℝ) ∉ s := fun h => hd 0 h ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∉ s := fun h => hd 1 h ⟨zero_le_one,le_rfl⟩
  have he : s ∩ Ioo (0:ℝ) 1 = ∅ := eq_empty_iff_forall_notMem.mpr
    fun u h => hd u h.1 ⟨h.2.1.le,h.2.2.le⟩
  simp [measureReal_def,gainLaw,Measure.add_apply,Measure.smul_apply,
    Measure.restrict_apply hs,Measure.dirac_apply' _ hs,he,h₀,h₁]

def gainSurvival (μ : Measure Ω) (X : ℕ → Ω → ℝ) (a c L : ℝ) (N : Option ℕ) (t : ℝ) :=
  μ.real {ω | t < gain a c L (fun i => X i ω) N}

theorem gain_convergence (H : Clock μ X K v) (ha : 0 ≤ a) (hc : 1 < c)
    (ht : t ≠ 0) (N : ℝ → Option ℕ)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      Tendsto (fun L => joint μ X a L (c*L) (N L) x y) atTop (𝓝 (survival c x y))) :
    Tendsto (fun L => gainSurvival μ X a c L (N L) t) atTop
      (𝓝 ((gainLaw c).real (Ioi t))) := by
  letI := gain_probability hc
  rcases lt_or_gt_of_ne ht with hlo|hlo
  · have hz : (gainLaw c).real (Iic t) = 0 :=
      gainLaw_null _ measurableSet_Iic (fun _ hu h => hlo.not_ge (h.1.trans hu))
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,hz,sub_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with L hL
    have he : {ω | t < gain a c L (fun i => X i ω) (N L)} = univ :=
      eq_univ_of_forall (fun _ => hlo.trans_le (gain_support ha hc hL _ _).1)
    rw [gainSurvival,he,probReal_univ]
  rcases lt_or_ge t 1 with hhi|hhi
  · have hi : t ∈ Ioo (0:ℝ) 1 := ⟨hlo,hhi⟩
    rw [gain_interior hc hi]
    refine (gain_of_joint (μ := μ) _ _ (fun L => exponent_measurable H.measurable a L (N L))
      (fun L => exponent_measurable H.measurable a (c*L) (N L)) hc hi hr).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [tailGain,gainSurvival,gain_identity hc hL]
  · rw [gainLaw_null c measurableSet_Ioi (fun _ hu h => (h.2.trans hhi).not_gt hu)]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with L hL
    have he : {ω | t < gain a c L (fun i => X i ω) (N L)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ h => ((gain_support ha hc hL _ _).2.trans hhi).not_gt h)
    rw [gainSurvival,he,measureReal_empty]

theorem two_scale_gain (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hb : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ) (ha : 0 ≤ a) (hc : 1 < c) (ht : t ≠ 0) :
    Tendsto (fun L => gainSurvival μ X a c L none t) atTop (𝓝 ((gainLaw c).real (Ioi t))) ∧
    ∀ m : ℝ → ℕ, Tendsto (fun L => (m L:ℝ)/L^2) atTop atTop →
      Tendsto (fun L => gainSurvival μ X a c L (some (m L)) t) atTop
        (𝓝 ((gainLaw c).real (Ioi t))) := by
  have H := of_iid hm hi hid hb hz hv
  exact ⟨gain_convergence H ha hc ht (fun _ => none)
    (fun _ hx _ hy => H.two_infinite ha hc hx hy), fun m h =>
      gain_convergence H ha hc ht (fun L => some (m L))
        (fun _ hx _ hy => H.two_finite ha hc h hx hy)⟩

theorem gain_density (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ Ioo (0:ℝ) 1) :
    gainLaw c s = ENNReal.ofReal ((c-1)/c) * volume s := by
  have h₀ : (0:ℝ) ∉ s := fun h' => lt_irrefl _ (h h').1
  have h₁ : (1:ℝ) ∉ s := fun h' => lt_irrefl _ (h h').2
  simp [gainLaw,Measure.add_apply,Measure.smul_apply,Measure.restrict_apply hs,
    Measure.dirac_apply' _ hs,inter_eq_left.mpr h,h₀,h₁]

theorem gain_measurable (hm : ∀ i, Measurable (X i)) (a c L : ℝ) (N : Option ℕ) :
    Measurable (fun ω => gain a c L (fun i => X i ω) N) :=
  ((record_measurable hm a (c*L) N).log.sub (record_measurable hm a L N).log).div_const _

theorem gain_cdf (hm : ∀ i, Measurable (X i)) (hc : 1 < c)
    (N : ℝ → Option ℕ)
    (ht : Tendsto (fun L => gainSurvival μ X a c L (N L) t)
      atTop (𝓝 ((gainLaw c).real (Ioi t)))) :
    Tendsto (fun L => μ.real {ω | gain a c L (fun i => X i ω) (N L) ≤ t})
      atTop (𝓝 ((gainLaw c).real (Iic t))) := by
  letI := gain_probability hc
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]
  apply (tendsto_const_nhds.sub ht).congr'
  filter_upwards with L
  have he := measurableSet_lt (measurable_const (a := t)) (gain_measurable hm a c L (N L))
  rw [gainSurvival,← probReal_univ (μ := μ),← measureReal_compl he]
  simp only [compl_setOf,not_lt]

assert_kernel_only gain_density
assert_kernel_only gain_cdf
assert_kernel_only two_scale_gain
end TetraStereo.Engine.RingSaddle.SplitExit
