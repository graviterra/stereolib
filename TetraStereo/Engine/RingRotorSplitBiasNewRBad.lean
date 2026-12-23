import TetraStereo.Engine.RingRotorSplitBiasNewRDepth

/-! # Outer probability control of every incorrectly positioned root -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)


open Uniform (Band worst)
open Launch (normal)

def bad (l r c ε : ℝ) := {ω | ∃ s ∈ Icc l r, E.Z s ω = 0 ∧
  ¬ (E.Z l ω * E.Z r ω < 0 ∧ |s-c-log (|E.Z l ω / E.Z r ω|)| < ε)}

theorem bad_subset (he : 0 < ε) (hm : 0 < m) (l r c : ℝ) :
    E.bad l r c ε ⊆ {ω | |E.Z l ω| < m} ∪ {ω | |E.Z r ω| < m} ∪
      {ω | ENNReal.ofReal (depth ε m ^ 2) ≤ worst (E.error l r c) l r ω} := by
  rintro ω ⟨s,hs,hz,hn⟩
  by_cases hh : |E.Z l ω| < m ∨ |E.Z r ω| < m
  · exact Or.inl hh
  push Not at hh
  right
  have hu : depth ε m ≤ |leftWeight (s-c)*E.Z l ω + rightWeight (s-c)*E.Z r ω| :=
    le_of_not_gt fun h => hn (rotation_depth he hm hh.1 hh.2 h)
  simp only [mem_setOf_eq,worst]
  apply le_iSup_of_le s
  apply le_iSup_of_le hs
  apply ENNReal.ofReal_le_ofReal
  rw [error,hz,zero_sub,neg_sq,← sq_abs (leftWeight _ * _ + _)]
  exact pow_le_pow_left₀ (depth_pos he hm).le hu _

theorem worst_ae (hl : l < r) (c : ℝ) :
    AEMeasurable (worst (E.error l r c) l r) μ := by
  suffices Band μ (E.error l r c) l r 8 from this.worst_ae hl
  refine ⟨by norm_num,fun t _ => (E.error_lp l r c t).integrable_sq,
    ?_,?_,fun _ _ h => E.error_increment l r c h,E.error_cont l r c⟩
  · intro s _
    unfold error
    rw [E.mse,weight_unit]
    obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := weight_bounds (s-c)
    have ht := mul_le_of_le_one_left hb ha'
    linarith only [mul_le_mul_of_nonneg_left (E.covariance_abs l r).2 (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left (E.covariance_abs l s).1 ha,
      mul_le_mul_of_nonneg_left (E.covariance_abs s r).1 hb,ht,ha',hb']
  intro s t
  exact ((E.error_lp l r c t).sub (E.error_lp l r c s)).integrable_sq

theorem anchor_law (s m : ℝ) :
    μ {ω | |E.Z s ω| < m} = normal {x | |x| < m} := by
  have hh : μ.map (E.Z s) = normal := by simpa [normal] using E.pair s s 1 0
  rw [← hh, Measure.map_apply (E.measurable_Z s)
    (measurableSet_lt measurable_id'.abs measurable_const)]
  rfl

theorem bad_bound (hl : l < r) (he : 0 < ε) (hm : 0 < m) (c : ℝ) :
    μ (E.bad l r c ε) ≤ normal {x | |x| < m} + normal {x | |x| < m} +
      (∫⁻ ω, worst (E.error l r c) l r ω ∂μ) / ENNReal.ofReal (depth ε m ^ 2) := by
  refine (measure_mono (E.bad_subset he hm l r c)).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans ?_) ?_))
  · rw [E.anchor_law,E.anchor_law]
  exact meas_ge_le_lintegral_div (E.worst_ae hl c)
    (ENNReal.ofReal_pos.mpr (pow_pos (depth_pos he hm) _)).ne' ENNReal.ofReal_ne_top

assert_kernel_only bad_subset
assert_kernel_only bad_bound
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
