import TetraStereo.Engine.RingRotorSplitExitDiagonal

/-!
# The scalar gain distribution from joint survival, including both atoms
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitExit

variable {c t : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gain_of_joint (U V : ℝ → Ω → ℝ) (hU : ∀ L, Measurable (U L))
    (hV : ∀ L, Measurable (V L)) (hc : 1 < c) (ht : t ∈ Ioo (0:ℝ) 1)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      Tendsto (fun L => rect μ (U L) (V L) x y) atTop (𝓝 (survival c x y))) :
    Tendsto (fun L => tailGain μ (U L) (V L) c t) atTop (𝓝 (gainTail c t)) := by
  have hs (n j : ℕ) (hn : 0 < n) (hj : j ≤ 1) :
      Tendsto (fun L => stair (rect μ (U L) (V L)) c t n j) atTop
        (𝓝 (stair (survival c) c t n j)) := by
    unfold stair
    apply tendsto_finset_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hz := cut_mem hc ht (grid_mem hn (show i+j ≤ n by omega))
    exact (hr _ (grid_mem hn hi'.le) _ hz).sub (hr _ (grid_mem hn hi') _ hz)
  have ha : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hb : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub ((hr _ ha _ ha).sub (hr _ hb _ ha))
  rw [branches hc,branches hc] at he
  norm_num at he
  apply tendsto_order.mpr
  constructor
  · intro a ha'
    obtain ⟨n,hl,hn⟩ := (((stair_limit hc ht 1 le_rfl).eventually (lt_mem_nhds ha')).and
      (eventually_gt_atTop 0)).exists
    filter_upwards [(hs n 1 hn le_rfl).eventually (lt_mem_nhds hl)] with L hL
    exact hL.trans_le (stair_bound μ (hU L) (hV L) hc hn t).1
  · intro a ha'
    obtain ⟨n,hl,hn⟩ := (((stair_limit hc ht 0 (by decide)).eventually (gt_mem_nhds ha')).and
      (eventually_gt_atTop 0)).exists
    have hv := (hs n 0 hn (by decide)).add he
    rw [add_zero] at hv
    filter_upwards [hv.eventually (gt_mem_nhds hl)] with L hL
    exact (stair_bound μ (hU L) (hV L) hc hn t).2.trans_lt hL

def gainLaw (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/(2*c)) • Measure.dirac (0:ℝ) +
    ENNReal.ofReal ((c-1)/c) • volume.restrict (Ioo (0:ℝ) 1) +
    ENNReal.ofReal (1/(2*c)) • Measure.dirac (1:ℝ)

theorem gain_probability (hc : 1 < c) : IsProbabilityMeasure (gainLaw c) := by
  have hp := zero_lt_one.trans hc
  have ha : 0 ≤ 1/(2*c) := by positivity
  have hb := div_nonneg (sub_nonneg.mpr hc.le) hp.le
  constructor
  simp only [gainLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    measure_univ,mul_one,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) ha,
    show 1/(2*c)+(c-1)/c+1/(2*c) = 1 by field_simp; ring, ENNReal.ofReal_one]

theorem gain_atoms (c : ℝ) :
    gainLaw c {0} = ENNReal.ofReal (1/(2*c)) ∧
    gainLaw c {1} = ENNReal.ofReal (1/(2*c)) := by
  have h (x : ℝ) : volume.restrict (Ioo (0:ℝ) 1) {x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  simp [gainLaw,Measure.add_apply,Measure.smul_apply,h]

theorem gain_interior (hc : 1 < c) (ht : t ∈ Ioo (0:ℝ) 1) :
    (gainLaw c).real (Ioi t) = gainTail c t := by
  have hp := zero_lt_one.trans hc
  have ha : 0 ≤ 1/(2*c) := by positivity
  have hb := div_nonneg (sub_nonneg.mpr hc.le) hp.le
  letI := gain_probability hc
  have hn := measure_ne_top (gainLaw c) (Ioi t)
  unfold gainLaw at hn
  rw [Measure.add_apply,ENNReal.add_ne_top] at hn
  have hf := hn.1
  rw [Measure.add_apply,ENNReal.add_ne_top] at hf
  have h₀ : (Measure.dirac (0:ℝ)).real (Ioi t) = 0 := by
    rw [measureReal_def,Measure.dirac_apply' _ measurableSet_Ioi]
    simp [ht.1.not_gt]
  have h₁ : (Measure.dirac (1:ℝ)).real (Ioi t) = 1 := by
    rw [measureReal_def,Measure.dirac_apply' _ measurableSet_Ioi]
    simp [ht.2]
  unfold gainLaw gainTail
  rw [measureReal_add_apply hn.1 hn.2,measureReal_add_apply hf.1 hf.2,
    measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply measurableSet_Ioi,Ioi_inter_Ioo,max_eq_left ht.1.le,
    Real.volume_real_Ioo_of_le ht.2.le,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,h₀,h₁]
  field_simp
  ring

assert_kernel_only gain_of_joint
assert_kernel_only gain_probability
assert_kernel_only gain_atoms
assert_kernel_only gain_interior
end TetraStereo.Engine.RingSaddle.SplitExit
