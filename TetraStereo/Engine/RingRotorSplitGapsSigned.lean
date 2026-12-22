import TetraStereo.Engine.RingRotorSplitGapsGlobal

/-! # Selection of simple, directionally marked half roots -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Inverse
open Response.Clock
variable {K : ℕ → Curve} {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v : ℝ} {j k : ℕ} {f : ℝ → ℝ}

def SignedTurn (f : ℝ → ℝ) (z : ℝ) (up : Bool) :=
  ∃ U W T a b c p q r : ℝ, 0 < U ∧ U < W ∧ W < T ∧
    Records f 0 U a p ∧ Records f U W b q ∧ Records f W T c r ∧
    SwitchTable up a b c p q r z

def SignedRoot (K : Curve) (up : Bool) (x : ℝ) :=
  slope K x = 1/2 ∧ 1/8 ≤ (if up then deriv (slope K) x else -deriv (slope K) x)

theorem SignedTurn.select {up : Bool} (hs : SignedTurn f z up) (ha : 0 < α)
    (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) :
    ∃ r : ℕ → ℝ, Tendsto (fun n => r n / L n) atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, SignedRoot (response ha S N n) up (r n) := by
  obtain ⟨U,W,T,a,b,c,p,q,r,hu,hw,hk,hx,hy,hz,hs⟩ := hs
  obtain ⟨j,k,_,_,d,hd,hh⟩ := hs.path ht hf hN ha.le hu hw hk hx hy hz
  have h₁ := hx.rates ht hf le_rfl hu ha.le
  rw [cut_zero] at h₁
  let C := fun n => (switchPatch up (cut L v U) (cut L v W) (cut L v T) j k L n).center α (S n)
  have hc : Tendsto (fun n => C n / L n) atTop (𝓝 z) :=
    hs.center h₁ (hy.rates ht hf hu.le hw ha.le) (cut L v T) j k
  have he := decay hd ht.large
  have h₄ : Tendsto (fun n => (exp (-d*L n))^4) atTop (𝓝 0) := by simpa using he.pow 4
  have hv : Tendsto (fun n => tolerance (exp (-d*L n))) atTop (𝓝 0) := by
    simpa [tolerance] using he.const_mul (loss 1+loss 2)
  let P := fun n x => SignedRoot (response ha S N n) up x ∧ |x-C n| ≤ 1
  have hP : ∀ᶠ n in atTop, ∃ x, P n x := by
    filter_upwards [hh 1 one_pos,first_covered hN,he.eventually (gt_mem_nhds one_pos),
      h₄.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16))] with n hp hn he' hs' hv'
    obtain ⟨x,_,hx,hg,hw,_⟩ := (hp.1.matching ha (ht.start n) hs'.le).half
      (regular ha _ hn).1 (exp_pos _) he'.le hv'.le hp.1.lo hp.1.hi
    exact ⟨x,⟨hx,hg⟩,hw.trans (by linarith)⟩
  let R := fun n => Classical.epsilon (P n)
  have hr : ∀ᶠ n in atTop, P n (R n) := hP.mono fun _ hn => Classical.epsilon_spec hn
  refine ⟨R,?_,hr.mono fun _ hn => hn.1⟩
  have ho := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht.large
  have hl := hc.sub ho
  have hu' := hc.add ho
  rw [sub_zero] at hl
  rw [add_zero] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu' ?_ ?_
  · filter_upwards [hr] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hn.2).1]) (ht.scale n).le
  · filter_upwards [hr] with n hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hn.2).2]) (ht.scale n).le

assert_kernel_only SignedTurn.select

end TetraStereo.Engine.RingSaddle.Profile.Block
