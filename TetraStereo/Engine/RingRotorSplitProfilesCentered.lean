import TetraStereo.Engine.RingRotorSplitProfilesGains

/-! # Gain estimates centered at measured half roots over compact sets of factors -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

variable {A : Finset ℝ} {u : ℝ → Bool} {δ ε : ℝ}


theorem Band.ratio (H : Band K L C M up l z h)
    (hr : Tendsto (fun n => r n/L n) atTop (𝓝 z))
    (hs : ∀ᶠ n in atTop, SignedRoot (K n) up (r n))
    (T : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, GainAt (K n) (r n) T ε := by
  let F := fun t => 4*(t^4+4*tolerance t)
  have hf : Continuous F := by unfold F tolerance; fun_prop
  have h₀ : F 0 < min 1 (ε/(2*(2+exp T ^ 2))) := by
    have hp : 0 < min 1 (ε/(2*(2+exp T ^ 2))) := by positivity
    simpa [F,tolerance] using hp
  obtain ⟨t,⟨ht,ht',ht''⟩,hε⟩ := ((small_tolerance (by norm_num : (0:ℝ)<1/16)).and
    (((hf.tendsto 0).eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨h₁,h₂⟩ := Block.margins H.top H.lo H.hi hr
  filter_upwards [H.compare (t^4) (by positivity),H.source,H.margins (-1) 1,hs,H.root_mem hr,
    h₁.eventually (eventually_ge_atTop T),h₂.eventually (eventually_ge_atTop T)]
    with n hm hk hv hs' hr' hl hh
  obtain ⟨w,_,_,_,hc,hu⟩ := hm.half hk ht ht' ht'' (by linarith [hv.1]) hv.2
  rw [← hu _ hr' hs'.1] at hc
  intro k hpos hT
  rw [hs'.ascending_eq]
  obtain ⟨hp,hb⟩ := gain_bounds up hpos hT
  refine ratio_error (div_pos (hk.pos _ (exp_pos _)) (hk.pos _ (exp_pos _))) hp hb ?_
  have hm' := hm.gain_error hk hpos (r := r n) ⟨hr'.1,by linarith [hr'.2]⟩
    ⟨by linarith [(abs_le.mp hT).1],by linarith [(abs_le.mp hT).2]⟩
  exact hm'.trans_lt (lt_of_le_of_lt (show _ ≤ F t by unfold F; linarith) hε)

assert_kernel_only Band.ratio
end TetraStereo.Engine.RingSaddle.Profile.Block
