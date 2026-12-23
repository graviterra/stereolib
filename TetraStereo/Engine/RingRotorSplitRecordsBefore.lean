import TetraStereo.Engine.RingRotorSplitRecordsLeg

/-! # The old maximum and the earlier cut when the incoming endpoint is lower -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Extrema

variable {f : ℝ → ℝ} {U W T z d a p : ℝ}

theorem lower_endpoint (hf : Extrema.Path f) (hz : 0 < z) (hm : mark f z = 0) :
    f (hit f z) = low f z := by
  have he := hf.endpoint hz
  rw [hm] at he
  linarith [hf.range_eq hz.le]

theorem old_record_cut (hf : Extrema.Path f) (hz : 0 < z) (hm : mark f z = 0) :
    ∃ U p x : ℝ, 0 < U ∧ U < hit f z ∧ x ∈ Ico 0 U ∧ f x = high f z ∧
      Records f 0 U (high f z) p ∧ p < -low f z := by
  obtain ⟨x,hx,he⟩ := hf.high_attained z
  have hl := lower_endpoint hf hz hm
  have hxt : x < hit f z := by
    refine lt_of_le_of_ne hx.2 ?_
    intro e
    rw [e] at he
    linarith [hf.range_eq hz.le]
  obtain ⟨U,hU,hU'⟩ := exists_between hxt
  have hU₀ := hx.1.trans_lt hU
  obtain ⟨a,p,hr⟩ := records_exist hf.cont hU₀.le
  obtain ⟨t,ht,hmax⟩ := hr.top
  have ha : a = high f z := by
    refine le_antisymm (hmax.ge.trans (hf.le_high ⟨ht.1,ht.2.trans hU'.le⟩)) ?_
    exact he.ge.trans (hr.box x ⟨hx.1,hU.le⟩).1
  refine ⟨U,p,x,hU₀,hU',⟨hx.1,hU⟩,he,ha ▸ hr,?_⟩
  obtain ⟨w,hw,hmin⟩ := hr.bot
  rw [← hmin,neg_lt_neg_iff]
  refine lt_of_le_of_ne (hf.low_le ⟨hw.1,hw.2.trans hU'.le⟩) ?_
  intro eq
  exact (hw.2.trans_lt hU').not_ge ((hf.endpoint_first hz).2 ⟨hw.1,eq.symm.trans hl.symm⟩)

theorem short_extension (hf : Extrema.Path f) (hz : 0 < z) (hm : mark f z = 0)
    (ht : hit f z < T) :
    ∃ W : ℝ, hit f z < W ∧ W < T ∧ ∀ w ∈ Icc (hit f z) W, f w < high f z := by
  have hx : f (hit f z) < high f z := by
    rw [lower_endpoint hf hz hm]
    linarith [hf.range_eq hz.le]
  have h := (hf.cont.tendsto (hit f z)).eventually (gt_mem_nhds hx)
  obtain ⟨a,ha,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.filter_mono nhdsWithin_le_nhds)
  obtain ⟨W,hW,hW'⟩ := exists_between (lt_min ht ha)
  refine ⟨W,hW,hW'.trans_le (min_le_left _ _),fun w hw => ?_⟩
  rcases hw.1.eq_or_lt with hs|hs
  · exact hs ▸ hx
  exact hb ⟨hs,hw.2.trans_lt (hW'.trans_le (min_le_right _ _))⟩

assert_kernel_only old_record_cut
assert_kernel_only short_extension
end TetraStereo.Engine.RingSaddle.Profile.Block
