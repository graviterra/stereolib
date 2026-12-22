import TetraStereo.Engine.RingRotorSplitArcAnchor
import TetraStereo.Engine.RingRotorSplitProfileNewPassage

/-! # Log-precision error controls correlation for either orientation of a switch -/
set_option autoImplicit false
noncomputable section
open Real Set
namespace TetraStereo.Engine.RingSaddle.Spectral
open Profile
open TetraStereo.Engine.RingSaddle.Profile (model model_energy energy Matches)

/-- The covariance as a function of horizontal and vertical increments. -/
def mix (d h : ℝ) := (exp (-h) + exp (-(d-h))) / (1 + exp (-d))

theorem compare_mix {d h k e : ℝ} (hh : |h-k| ≤ e) :
    mix d h ≤ exp e * mix d k := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  unfold mix
  rw [← mul_div_assoc, mul_add, ← exp_add, ← exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by linarith))

def soft (x : ℝ) := log (√(rise x))

theorem soft_neg (x : ℝ) : soft (-x) = soft x - x := by
  have he := exp_pos x
  have hr : rise (-x) = rise x / exp x ^ 2 := by
    unfold rise
    rw [exp_neg]
    field_simp
    ring
  unfold soft
  rw [hr,sqrt_div (rise_pos x).le,sqrt_sq he.le,
    log_div (sqrt_pos.mpr (rise_pos x)).ne' he.ne',log_exp]

theorem mix_soft (x y : ℝ) :
    mix (y-x) (soft y - soft x) = rotationKernel x y := by
  have hx := exp_pos x
  have hy := exp_pos y
  have hu := sqrt_pos.mpr (rise_pos x)
  have hv := sqrt_pos.mpr (rise_pos y)
  unfold mix rotationKernel
  rw [neg_sub, show -(y-x-(soft y-soft x)) = x-y+(soft y-soft x) by ring, neg_sub,
    exp_add,exp_sub,exp_sub,exp_sub]
  unfold soft
  rw [exp_log hu,exp_log hv]
  field_simp
  simp only [sq_sqrt (rise_pos x).le,sq_sqrt (rise_pos y).le]
  unfold rise
  ring

theorem mix_model (up : Bool) (c s t : ℝ) :
    mix (t-s) (energy (model up c) t - energy (model up c) s) =
      rotationKernel (s-c) (t-c) := by
  have hg (x : ℝ) : log (1+exp (2*x))/2 = soft x := by
    rw [soft,log_sqrt (rise_pos x).le,rise,two_mul,exp_add,sq]
  rw [← mix_soft,show t-c-(s-c) = t-s by ring,model_energy]
  cases up
  · simp only [Bool.false_eq_true,if_false,neg_mul,← mul_neg,neg_div,hg,soft_neg]
    rw [show -(soft (t-c)-(t-c)) - -(soft (s-c)-(s-c)) =
      t-s-(soft (t-c)-soft (s-c)) by ring]
    unfold mix
    rw [sub_sub_cancel,add_comm]
  · simp only [if_true,hg]

assert_kernel_only mix_model
assert_kernel_only compare_mix
end TetraStereo.Engine.RingSaddle.Spectral
