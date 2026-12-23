import TetraStereo.Engine.RingRotorSplitRecordsBefore
import TetraStereo.Engine.RingRotorSplitRecordsPeaks

/-! # The exact strict table on a falling leg and at its terminal switch -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Extrema Wiener

variable {f : ℝ → ℝ} {U W T z d a p : ℝ}

/-- On a lower-growth leg strictly away from a switch, the two cuts
are chosen on either side of first attainment, before the next turn. -/
theorem lower_steady (hf : Extrema.Path f) (hp : Lone f) (hz : 0 < z)
    (hm : mark f z = 0) (hn : ¬Extrema.Switch f z) : SteadyAt f z := by
  obtain ⟨d,hd,hs,he⟩ := right_leg hf hz
  have hd₀ := hz.trans hd
  have hmd := (not_not.mp (mt hs.mpr hn)).trans hm
  rw [hmd,mul_zero] at he
  obtain ⟨U,p,x,hu,hu',hx,hmax,h₁,hp'⟩ := old_record_cut hf hz hm
  have ht := hu'.trans (hf.hit_strict hz.le hd)
  obtain ⟨b,q,h₂⟩ := records_exist hf.cont ht.le
  refine ⟨false,U,hit f d,high f z,b,p,q,hu,ht,h₁,h₂,?_⟩
  simp only [SteadyTable,Bool.false_eq_true,↓reduceIte]
  refine ⟨?_,?_,?_⟩
  · linarith [hf.range_eq hz.le]
  · obtain ⟨w,hw,heq⟩ := h₂.top
    rw [← heq,← hmax]
    rcases hw.2.eq_or_lt with e|e
    · rw [e,lower_endpoint hf hd₀ hmd,hmax]
      linarith [hf.range_eq hd₀.le]
    refine hp x w (hit f d) hx.1 (hx.2.trans_le hw.1) e ?_
    intro t ht
    exact (hf.le_high ht).trans_eq ((sub_eq_zero.mp he).trans hmax.symm)
  · have hy := (h₂.box (hit f d) ⟨ht.le,le_rfl⟩).2
    rw [lower_endpoint hf hd₀ hmd] at hy
    linarith [hf.range_eq hd₀.le]

/-- Immediately after a lower-to-upper turn the minimum is fixed,
whereas the maximum has advanced strictly. -/
theorem rise_leg (hf : Extrema.Path f) (hs : Extrema.Switch f z) (hm : mark f z = 0) :
    ∃ d > z, low f d = low f z ∧ f (hit f d) = high f d ∧ high f z < high f d := by
  obtain ⟨d,hd,he,hr⟩ := right_leg hf hs.1
  have hm' := (mark_cases f d).resolve_left (fun e => he.mp hs (e.trans hm.symm))
  have hd₀ := hs.1.trans hd
  have hh := hf.endpoint hd₀
  rw [hm'] at hh hr
  exact ⟨d,hd,by linarith [hf.range_eq hs.1.le,hf.range_eq hd₀.le],by linarith,by linarith⟩

assert_kernel_only lower_steady
assert_kernel_only rise_leg
end TetraStereo.Engine.RingSaddle.Profile.Block
