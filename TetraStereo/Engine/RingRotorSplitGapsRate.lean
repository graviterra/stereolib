import TetraStereo.Engine.RingRotorSplitProfileNewBlockPartition

/-! # Logarithmic rates for deterministic switch cuts -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

def Rate (L X : ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < X n) ∧ Tendsto (fun n => log (X n)/(2*L n)) atTop (𝓝 a)

def Fast (L X : ℕ → ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, X n ≤ exp (-γ * L n)

variable {L X Y : ℕ → ℝ} {a b : ℝ}

theorem Rate.mul (hx : Rate L X a) (hy : Rate L Y b) :
    Rate L (fun n => X n * Y n) (a+b) := by
  constructor
  · filter_upwards [hx.1,hy.1] with n hp hq using mul_pos hp hq
  refine (hx.2.add hy.2).congr' ?_
  filter_upwards [hx.1,hy.1] with n hp hq
  simp only [log_mul hp.ne' hq.ne',add_div]

theorem Rate.div (hx : Rate L X a) (hy : Rate L Y b) :
    Rate L (fun n => X n / Y n) (a-b) := by
  constructor
  · filter_upwards [hx.1,hy.1] with n hp hq using div_pos hp hq
  refine (hx.2.sub hy.2).congr' ?_
  filter_upwards [hx.1,hy.1] with n hp hq
  simp only [log_div hp.ne' hq.ne',sub_div]

theorem Rate.scale (hL : Tendsto L atTop atTop) (a d : ℝ) :
    Rate L (fun n => exp (2*(a*L n+d))) a := by
  refine ⟨Eventually.of_forall (fun _ => exp_pos _),?_⟩
  have t := (tendsto_const_nhds (x:=a)).add ((tendsto_const_nhds (x:=d)).div_atTop hL)
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [log_exp]
  field_simp

theorem Rate.fast (hx : Rate L X a) (hL : Tendsto L atTop atTop) (ha : a < 0) :
    Fast L X := by
  refine ⟨-a,by linarith,?_⟩
  filter_upwards [hx.1,hL.eventually (eventually_gt_atTop 0),
    hx.2.eventually (gt_mem_nhds (show a < a/2 by linarith))] with n hp hn he
  rw [← log_le_iff_le_exp hp]
  have h := (div_lt_iff₀ (show 0 < 2*L n by positivity)).mp he
  linarith

theorem Fast.add (hx : Fast L X) (hy : Fast L Y) (hL : Tendsto L atTop atTop) :
    Fast L (fun n => X n + Y n) := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  let d := min u v
  have hd : 0 < d := lt_min hu hv
  have hi := tendsto_exp_atTop.comp (hL.const_mul_atTop (show 0 < d/2 by positivity))
  refine ⟨d/2,by positivity,?_⟩
  filter_upwards [hx,hy,hL.eventually (eventually_gt_atTop 0),
    hi.eventually (eventually_ge_atTop 2)] with n hX hY hn he
  change 2 ≤ exp (d/2 * L n) at he
  calc
    _ ≤ exp (-d*L n) + exp (-d*L n) := add_le_add
      (hX.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left u v)) hn.le)))
      (hY.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right u v)) hn.le)))
    _ ≤ exp (d/2*L n) * exp (-d*L n) := by rw [← two_mul]; gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

assert_kernel_only Fast.add

end TetraStereo.Engine.RingSaddle.Profile.Block
