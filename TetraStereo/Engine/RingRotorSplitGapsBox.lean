import TetraStereo.Engine.RingRotorSplitGapsCell

/-! # Subexponential factors in the clock sums -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

variable {L X Y : ℕ → ℝ} {a b : ℝ}

theorem Rate.quadratic (hL : Tendsto L atTop atTop) (hb : 0 < b) :
    Rate L (fun n => b*L n^2) 0 := by
  have hi : Rate L L 0 := by
    refine ⟨hL.eventually (eventually_gt_atTop 0),?_⟩
    have t := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).div_const 2
    rw [zero_div] at t
    refine t.congr fun n => ?_
    simp only [Function.comp_apply,id_eq,div_div,mul_comm]
  have hc : Rate L (fun _ => b) 0 :=
    ⟨Eventually.of_forall fun _ => hb, (tendsto_const_nhds (x:=log b)).div_atTop
      (hL.const_mul_atTop (by norm_num : (0:ℝ)<2))⟩
  simpa only [add_zero,sq] using hc.mul (hi.mul hi)

theorem Rate.box (hL : Tendsto L atTop atTop) (hy : Rate L Y 0)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      exp (2*((a-ε)*L n)) ≤ X n ∧ X n ≤ Y n * exp (2*((a+ε)*L n))) :
    Rate L X a := by
  have hh : ∀ᶠ n in atTop, 0 < X n := by
    filter_upwards [hb 1 zero_lt_one] with n hn using (exp_pos _).trans_le hn.1
  refine ⟨hh,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro d hd
    let ε := (a-d)/2
    have hw : Rate L (fun n => exp (2*((a-ε)*L n))) (a-ε) := by
      simpa using Rate.scale hL (a-ε) 0
    filter_upwards [hb ε (by unfold ε; linarith),hL.eventually (eventually_gt_atTop 0),
      hw.2.eventually (lt_mem_nhds (show d < a-ε by unfold ε; linarith))] with n hn hp he
    exact he.trans_le (div_le_div_of_nonneg_right (log_le_log (exp_pos _) hn.1) (by positivity))
  · intro d hd
    let ε := (d-a)/2
    have hw : Rate L (fun n => exp (2*((a+ε)*L n))) (a+ε) := by
      simpa using Rate.scale hL (a+ε) 0
    filter_upwards [hb ε (by unfold ε; linarith),hL.eventually (eventually_gt_atTop 0),
      (hy.mul hw).2.eventually (gt_mem_nhds (show 0+(a+ε) < d by unfold ε; linarith)),hh]
      with n hn hp he hs
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log hs hn.2) (by positivity)) he

assert_kernel_only Rate.box
assert_kernel_only Rate.quadratic

end TetraStereo.Engine.RingSaddle.Profile.Block
