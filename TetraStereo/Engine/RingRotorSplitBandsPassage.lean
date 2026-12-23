import TetraStereo.Engine.RingRotorSplitBandsDerivatives

/-! # Two unique prescribed-level crossings bracket the actual half root -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

structure Passage (K : Curve) (up : Bool) (l h r d ε : ℝ) (x y : ℝ) : Prop where
  left : x ∈ Icc l h
  right : y ∈ Icc l h
  lower : align up (slope K) x = d
  upper : align up (slope K) y = 1-d
  before : x < r
  after : r < y
  width : |y-x-log ((1-d)/d)| < ε
  only_left : ∀ w ∈ Icc l h, align up (slope K) w = d → w = x
  only_right : ∀ w ∈ Icc l h, align up (slope K) w = 1-d → w = y

theorem Band.passage (H : Band K L C M up l z h)
    (hr : Tendsto (fun n => r n/L n) atTop (𝓝 z))
    (hs : ∀ᶠ n in atTop, slope (K n) (r n) = 1/2)
    (hd : 0 < d) (hd' : d < 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ x y,
      Passage (K n) up (l*L n) (h*L n) (r n) d ε x y := by
  have hd₁ : 0 < 1-d := by linarith
  let F := fun t => 2*tolerance t/(d*(1-d))
  have hf : Continuous F := by unfold F tolerance; fun_prop
  have h₀ : F 0 < ε := by simpa [F,tolerance] using he
  obtain ⟨t,⟨ht,ht',ht''⟩,hε⟩ := ((small_tolerance
    (show 0 < min (d*(1-d)/4) (1/16) by positivity)).and
    (((hf.tendsto 0).eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht''
  filter_upwards [H.compare (t^4) (by positivity),H.source,H.margins (-1) 1,
    H.margins (offset d-1) (offset (1-d)+1),hs,H.root_mem hr] with n hm hk hv hw hs' hr'
  obtain ⟨x,hx,y,hy,hdx,hdy,hxy,hw',hu,hv'⟩ := hm.width hk ht ht' hd hd' h₁
    (by linarith [hw.1]) (by linarith [hw.2])
  obtain ⟨w,_,_,_,_,huniq⟩ := hm.half hk ht ht' h₂ (by linarith [hv.1]) hv.2
  have hc : Continuous (slope (K n)) :=
    continuous_iff_continuousAt.mpr fun x => (hk.charted.analytic x).deriv.continuousAt
  have ha : Continuous (align up (slope (K n))) := by
    cases up
    · exact continuous_const.sub hc
    · exact hc
  obtain ⟨s,hsx,hsy⟩ := intermediate_value_Icc hxy.le ha.continuousOn
    (show 1/2 ∈ Icc (align up (slope (K n)) x) (align up (slope (K n)) y) by
      rw [hdx,hdy]; exact ⟨hd'.le,by linarith⟩)
  have hs₀ : slope (K n) s = 1/2 := by
    cases up <;> simp only [align,Bool.false_eq_true,↓reduceIte] at hsy <;> linarith
  have heq := (huniq s (Icc_subset_Icc hx.1 hy.2 hsx) hs₀).trans (huniq _ hr' hs').symm
  subst s
  refine ⟨x,y,hx,hy,hdx,hdy,lt_of_le_of_ne hsx.1 ?_,lt_of_le_of_ne hsx.2 ?_,
    hw'.trans_lt hε,hu,hv'⟩
  · intro e
    rw [e] at hdx
    linarith
  · intro e
    rw [← e] at hdy
    linarith

assert_kernel_only Band.passage
end TetraStereo.Engine.RingSaddle.Profile.Block
