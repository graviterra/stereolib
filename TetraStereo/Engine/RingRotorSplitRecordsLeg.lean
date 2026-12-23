import TetraStereo.Engine.RingRotorSplitGapsOrdered
import TetraStereo.Engine.RingRotorSplitExtremaLast

/-! # The incoming endpoint and the next leg fix the eventual switch direction -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Extrema

variable {f : ℝ → ℝ} {U W T z d a p : ℝ}

theorem records_exist (hf : Continuous f) (h : U ≤ T) :
    ∃ a p, Records f U T a p := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) hf.continuousOn
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h) hf.continuousOn
  exact ⟨f x,-f y,fun _ ht => ⟨hmax ht,neg_le_neg (hmin ht)⟩,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩

theorem Records.reflect (hr : Records f U T a p) : Records (-f) U T p a := by
  obtain ⟨x,hx,he⟩ := hr.top
  exact ⟨fun t ht => ⟨(hr.box t ht).2,by simpa using (hr.box t ht).1⟩,hr.bot,
    ⟨x,hx,by simpa using he⟩⟩

theorem switch_neg (hf : Extrema.Path f) (hz : 0 < z) : Extrema.Switch (-f) z ↔ Extrema.Switch f z := by
  rw [Extrema.Switch,Extrema.Switch]
  have he : ∀ᶠ t in 𝓝[>] z, mark (-f) t ≠ mark (-f) z ↔ mark f t ≠ mark f z := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hf.mark_neg (hz.trans ht),hf.mark_neg hz]
    simp
  exact and_congr_right fun _ => eventually_congr he

theorem right_leg (hf : Extrema.Path f) (hz : 0 < z) :
    ∃ d > z, (Extrema.Switch f z ↔ mark f d ≠ mark f z) ∧
      high f d - high f z = (d-z) * mark f d := by
  obtain ⟨w,hw,y,hy⟩ := hf.mark_right_interval hz
  obtain ⟨d,hd,hd'⟩ := exists_between hw
  have he (t) (ht : t ∈ Ioc z d) : mark f t = mark f d :=
    (hy t ⟨ht.1,ht.2.trans_lt hd'⟩).trans (hy d ⟨hd,hd'⟩).symm
  refine ⟨d,hd,⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨t,ht,ht'⟩ := (h.2.and (Ioo_mem_nhdsGT hd)).exists
    exact fun e => ht ((he t ⟨ht'.1,ht'.2.le⟩).trans e)
  · intro hn
    refine ⟨hz,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hd] with t ht
    rwa [he t ⟨ht.1,ht.2.le⟩]
  have hi : (∫ t in z..d, mark f t) = ∫ _ in z..d, mark f d :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht =>
      he t (by simpa [uIoc_of_le hd.le] using ht))
  rw [hf.integral hz hd.le,intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi

assert_kernel_only right_leg
end TetraStereo.Engine.RingSaddle.Profile.Block
