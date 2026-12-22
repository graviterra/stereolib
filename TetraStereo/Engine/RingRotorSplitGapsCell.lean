import TetraStereo.Engine.RingRotorSplitGapsCenter

/-! # Root and mass certificates from the switch-cut and steady-cut tables -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

variable {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {u w k : ℕ → ℕ}
  {α a b c p q r l h z : ℝ} {up : Bool}

theorem decay {d : ℝ} (hd : 0 < d) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => exp (-d*L n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def] using
    tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))

theorem SteadyTable.cell (ht : SteadyTable up a b p q z) (hL : Tendsto L atTop atTop)
    (x : Rates L α S (fun _ => 0) u a p) (y : Rates L α S u k b q) :
    ∃ l h : ℝ, l < z ∧ z < h ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ N, 0 < u n → u n < k n → covers (k n) N →
        Cell α (S n) N (l*L n) (h*L n) 0 δ := by
  obtain ⟨l,h,hl,hh,hf⟩ := ht.fast hL x y
  obtain ⟨e,he,he'⟩ := hf 0
  obtain ⟨d,hd,hd'⟩ := hf (1/2)
  refine ⟨l,h,hl,hh,fun δ hδ => ?_⟩
  filter_upwards [he',hd',(decay hd hL).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    (decay he hL).eventually (gt_mem_nhds (show 0 < δ/2 by positivity))] with n h₁ h₂ h₃ h₄
  intro N hu hk hn
  refine Or.inl ⟨rfl,up,u n,k n,hu,hk,hn,h₂.trans_lt h₃,?_⟩
  rw [add_zero] at h₁
  linarith [h₁.trans_lt h₄]

theorem scaled_loss {d : ℝ} (hd : 0 < d) (hL : Tendsto L atTop atTop) (l h : ℝ) :
    Tendsto (fun n => 2*tolerance (exp (-d*L n))*(h*L n-l*L n)) atTop (𝓝 0) := by
  have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (hL.const_mul_atTop hd)).const_mul (2*(loss 1+loss 2)*(h-l)/d)
  rw [mul_zero] at t
  refine t.congr fun n => ?_
  simp only [Function.comp_apply,pow_one,tolerance,neg_mul]
  field_simp

theorem SwitchTable.cell (ht : SwitchTable up a b c p q r z) (hL : Tendsto L atTop atTop)
    (x : Rates L α S (fun _ => 0) u a p) (y : Rates L α S u w b q)
    (t : Rates L α S w k c r) :
    ∃ l h : ℝ, l < z ∧ z < h ∧ ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ N, Cuts (u n) (w n) (k n) N →
      (switchPatch up u w k l h L n).Valid α (S n) N ((exp (-d*L n))^4) ∧
      Cell α (S n) N (l*L n) (h*L n) 1 δ := by
  obtain ⟨l,h,hl,hh,hf⟩ := ht.fast hL x y t
  obtain ⟨g,hg,hg'⟩ := hf 2
  let d := g/4
  have hd : 0 < d := by unfold d; positivity
  have hc := ht.center x y k l h
  obtain ⟨h₁,h₂⟩ := margins hL hl hh hc
  have he := decay hd hL
  have hs : Tendsto (fun n => (exp (-d*L n))^4) atTop (𝓝 0) := by
    simpa using he.pow 4
  have hm := (scaled_loss hd hL l h).add (logistic_ends hL hl hh hc)
  have hv : Tendsto (fun n => tolerance (exp (-d*L n))) atTop (𝓝 0) := by
    simpa [tolerance] using he.const_mul (loss 1+loss 2)
  rw [add_zero] at hm
  refine ⟨l,h,hl,hh,d,hd,fun δ hδ => ?_⟩
  filter_upwards [hg',h₁.eventually (eventually_ge_atTop 1),
    h₂.eventually (eventually_ge_atTop 1),he.eventually (gt_mem_nhds zero_lt_one),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    hm.eventually (gt_mem_nhds hδ)] with n hb h1 h2 he' hs' hv' hm'
  intro N hN
  have hpn : (switchPatch up u w k l h L n).Valid α (S n) N ((exp (-d*L n))^4) := by
    refine ⟨hN,?_,?_,?_⟩
    · exact le_sub_comm.mp h1
    · rw [add_comm]; exact le_sub_iff_add_le.mp h2
    · rw [← exp_nat_mul]
      convert hb using 2
      unfold d
      norm_num
      ring
  exact ⟨hpn,Or.inr ⟨rfl,_,_,rfl,rfl,exp_pos _,he'.le,hs'.le,hv'.le,hpn,hm'.le⟩⟩

assert_kernel_only SteadyTable.cell
assert_kernel_only SwitchTable.cell

end TetraStereo.Engine.RingSaddle.Profile.Block
