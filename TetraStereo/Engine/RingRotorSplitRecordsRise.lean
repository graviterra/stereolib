import TetraStereo.Engine.RingRotorSplitRecordsLower

/-! # Three actual positive-length clock blocks at every rising switch -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Extrema Wiener

variable {f : ℝ → ℝ} {U W T z d a p : ℝ}

theorem rise_table (hf : Extrema.Path f) (hp : Lone f) (hn : Lone (-f))
    (hs : Extrema.Switch f z) (hm : mark f z = 0) : SignedTurn f z true := by
  obtain ⟨d,hd,hlo,hhi,hgt⟩ := rise_leg hf hs hm
  have hz := hs.1
  have hlt := lower_endpoint hf hz hm
  have ht := hf.hit_strict hz.le hd
  obtain ⟨U,p,x,hu,hu',hx,hmax,h₁,hp'⟩ := old_record_cut hf hz hm
  obtain ⟨W,hw,hw',hw₁⟩ := short_extension hf hz hm ht
  have huw := hu'.trans hw
  obtain ⟨b,q,h₂⟩ := records_exist hf.cont huw.le
  obtain ⟨c,r,h₃⟩ := records_exist hf.cont hw'.le
  have hq : q = -low f z := by
    obtain ⟨y,hy,he⟩ := h₂.bot
    have he' := (h₂.box (hit f z) ⟨hu'.le,hw.le⟩).2
    rw [hlt] at he'
    have hby := hf.low_le (c:=d) ⟨hu.le.trans hy.1,hy.2.trans hw'.le⟩
    rw [hlo] at hby
    exact le_antisymm (he.ge.trans (neg_le_neg hby)) he'
  refine ⟨U,W,hit f d,high f z,b,c,p,q,r,hu,huw,hw',h₁,h₂,h₃,?_⟩
  simp only [SwitchTable,↓reduceIte,hq]
  refine ⟨?_,?_,hp',?_,?_⟩
  · obtain ⟨y,hy,he⟩ := h₂.top
    rw [← he]
    rcases lt_or_ge y (hit f z) with e|e
    · rw [← hmax]
      exact hp x y (hit f z) hx.1 (hx.2.trans_le hy.1) e
        (fun _ hh => (hf.le_high hh).trans_eq hmax.symm)
    exact hw₁ y ⟨e,hy.2⟩
  · exact hgt.trans_le (hhi.ge.trans (h₃.box (hit f d) ⟨hw'.le,le_rfl⟩).1)
  · obtain ⟨y,hy,he⟩ := h₃.bot
    rw [← he,← hlt]
    rcases hy.2.eq_or_lt with e|e
    · rw [e,hhi,hlt]
      linarith [hf.range_eq hz.le]
    refine hn (hit f z) y (hit f d) (hf.hit_nonneg z) (hw.trans_le hy.1) e ?_
    intro t ht
    exact neg_le_neg (hlt.le.trans (hlo.ge.trans (hf.low_le ht)))
  · linarith [hf.range_eq hz.le]

assert_kernel_only rise_table
end TetraStereo.Engine.RingSaddle.Profile.Block
