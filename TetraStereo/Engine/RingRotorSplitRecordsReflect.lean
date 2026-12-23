import TetraStereo.Engine.RingRotorSplitRecordsRise

/-! # Strict tables at all positive levels, including the actual switching levels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Extrema Wiener

variable {f : ℝ → ℝ} {U W T z d a p : ℝ}

theorem steady_reflect (hr : SteadyAt (-f) z) : SteadyAt f z := by
  obtain ⟨up,U,T,a,b,p,q,hu,ht,hx,hy,hs⟩ := hr
  have hx' := hx.reflect
  have hy' := hy.reflect
  rw [neg_neg] at hx' hy'
  refine ⟨!up,U,T,p,q,a,b,hu,ht,hx',hy',?_⟩
  cases up <;> simp only [SteadyTable,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] at hs ⊢ <;> exact ⟨by linarith [hs.1],hs.2.1,by linarith [hs.2.2]⟩

theorem rise_reflect (hr : SignedTurn (-f) z true) : SignedTurn f z false := by
  obtain ⟨U,W,T,a,b,c,p,q,r,hu,hw,ht,hx,hy,hz,hs⟩ := hr
  have hx' := hx.reflect
  have hy' := hy.reflect
  have hz' := hz.reflect
  rw [neg_neg] at hx' hy' hz'
  refine ⟨U,W,T,p,q,r,a,b,c,hu,hw,ht,hx',hy',hz',?_⟩
  simp only [SwitchTable,Bool.false_eq_true,↓reduceIte] at hs ⊢
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  exact ⟨h₃,h₄,h₁,h₂,h₅.trans (add_comm _ _)⟩

theorem signed_of_switch (hf : Extrema.Path f) (hp : Lone f) (hn : Lone (-f))
    (hs : Extrema.Switch f z) : SignedTurn f z (decide (mark f z = 0)) := by
  rcases mark_cases f z with hm|hm
  · simp only [hm,decide_true]
    exact rise_table hf hp hn hs hm
  simp only [hm,one_ne_zero,decide_false]
  refine rise_reflect (rise_table hf.neg hn (by simpa using hp) ((switch_neg hf hs.1).mpr hs) ?_)
  rw [hf.mark_neg hs.1,hm,sub_self]

theorem steady_of_no_switch (hf : Extrema.Path f) (hp : Lone f) (hn : Lone (-f))
    (hz : 0 < z) (hs : ¬Extrema.Switch f z) : SteadyAt f z := by
  rcases mark_cases f z with hm|hm
  · exact lower_steady hf hp hz hm hs
  refine steady_reflect (lower_steady hf.neg hn hz ?_ (mt (switch_neg hf hz).mp hs))
  rw [hf.mark_neg hz,hm,sub_self]

assert_kernel_only signed_of_switch
assert_kernel_only steady_of_no_switch
end TetraStereo.Engine.RingSaddle.Profile.Block
