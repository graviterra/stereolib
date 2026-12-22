import TetraStereo.Engine.RingRotorSplitArcMissed
import TetraStereo.Engine.RingRotorSplitGapsPath

/-! # No missed crossing in the limit on an exponentially accurate switch patch -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open MeasureTheory Spectral Spectral.Experiment Launch.FiniteShift
variable {L C : ℕ → ℝ} {l r z d : ℝ}

theorem vanishing_pace (hd : 0 < d) (hL : Tendsto L atTop atTop) (l r : ℝ) :
    Tendsto (fun n => (r*L n-l*L n)*(√(tolerance (exp (-d*L n)))/π)) atTop (𝓝 0) := by
  have hh := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (hL.const_mul_atTop (half_pos hd))).const_mul
    (2*(r-l)*√(loss 1+loss 2)/(d*π))
  rw [mul_zero] at hh
  refine hh.congr fun n => ?_
  have he : exp (-d*L n) = exp (-(d/2*L n))^2 := by rw [sq,← exp_add];congr 1;ring
  simp only [Function.comp_apply,pow_one,tolerance]
  rw [he,Real.sqrt_mul (add_pos (loss_pos 1) (loss_pos 2)).le,Real.sqrt_sq (exp_pos _).le]
  field_simp

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    (E : (n : ℕ) → Experiment (ι n))
    {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ} {α : ℝ}
    {up : Bool} {u w k : ℕ → ℕ}

theorem missed_limit (hL : Tendsto L atTop atTop) (hl : l < z) (hr : z < r)
    (hd : 0 < d) (ha : 0 < α) (hs : ∀ n, S n 0 = 0)
    (hi : ∀ n x, (E n).info x = tail ha (S n) 0 (N n) (exp (-2*x)))
    (hp : ∀ᶠ n in atTop, (switchPatch up u w k l r L n).Valid α (S n) (N n)
      ((exp (-d*L n))^4))
    (hz : Tendsto (fun n => (switchPatch up u w k l r L n).center α (S n)/L n)
      atTop (𝓝 z)) :
    Tendsto (fun n => (standard (ι n ⊕ ι n)).real
      ((E n).missed (l*L n) (r*L n) 0)) atTop (𝓝 0) := by
  let c := fun n => (switchPatch up u w k l r L n).center α (S n)
  obtain ⟨h₁,h₂⟩ := margins hL hl hr hz
  have hx : Tendsto (fun n => exp (l*L n-c n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub,c] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h₁)
  have hy : Tendsto (fun n => exp (c n-r*L n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub,c] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h₂)
  have he := decay hd hL
  have h₄ : Tendsto (fun n => (exp (-d*L n))^4) atTop (𝓝 0) := by simpa using he.pow 4
  have hu := (Real.continuous_exp.continuousAt.tendsto.comp (h₄.const_mul 2)).sub_const 1
  have hv := (vanishing_pace hd hL l r).add
    ((Real.continuous_arcsin.continuousAt.tendsto.comp ((hx.add hy).add hu)).div_const π)
  simp only [Function.comp_def,add_zero,mul_zero,exp_zero,sub_self,arcsin_zero,zero_div] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hp,hL.eventually (eventually_gt_atTop 0),
    he.eventually (gt_mem_nhds one_pos),h₄.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hp hn hu hh
  have ho := hp.order
  have hb := ho.long.mono (ho.left.trans (ho.mid.trans ho.right))
  exact (E n).missed_switch (mul_lt_mul_of_pos_right (hl.trans hr) hn) (hi n)
    (regular ha _ hb).1 (hp.matching ha (hs n) hh.le) (exp_pos _) hu.le

assert_kernel_only vanishing_pace
assert_kernel_only missed_limit
end TetraStereo.Engine.RingSaddle.Profile.Block
