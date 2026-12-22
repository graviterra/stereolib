import TetraStereo.Engine.RingRotorSplitArcFinite
import TetraStereo.Engine.RingRotorSplitSpectralCrossings

/-! # The two losses of log precision determine the shared-noise correlation -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
variable {ι : Type} [Fintype ι] (E : Experiment ι)

def height (s : ℝ) := log (√(E.info s))

/-- The smaller of the increase of log precision and the increase of its complement. -/
def loss (s t : ℝ) :=
  min (E.height t - E.height s) (t-s-(E.height t - E.height s))

theorem covariance_losses (s t : ℝ) :
    E.covariance s t =
    (exp (-(E.height t - E.height s)) + exp (-(t-s-(E.height t-E.height s)))) /
      (1 + exp (s-t)) := by
  have hi := E.info_pos s
  have hj := E.info_pos t
  have hp := Real.sqrt_pos.mpr hi
  have hq := Real.sqrt_pos.mpr hj
  rw [E.covariance_identity,Real.sqrt_mul hi.le]
  have hh : exp (s-t) = amplitude t / amplitude s := by
    rw [show s-t = -t- -s by ring,exp_sub]; rfl
  rw [neg_sub, show -(t-s-(E.height t-E.height s)) = s-t+(E.height t-E.height s) by ring,
    exp_add,hh,exp_sub,exp_sub]
  unfold height
  rw [exp_log hp,exp_log hq]
  have hu : 0 < amplitude s := exp_pos _
  have hv : 0 < amplitude t := exp_pos _
  field_simp
  simp only [Real.sq_sqrt hi.le, Real.sq_sqrt hj.le]

theorem covariance_bounds (s t : ℝ) :
    exp (-E.loss s t)/(1+exp (s-t)) ≤ E.covariance s t ∧
    E.covariance s t ≤ 2*exp (-E.loss s t) := by
  rw [E.covariance_losses]
  have h := exp_pos (s-t)
  generalize ht : E.height t - E.height s = v
  unfold loss
  rw [ht]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rcases le_total v (t-s-v) with h'|h'
    · rw [min_eq_left h']; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [min_eq_right h']; exact le_add_of_nonneg_left (exp_pos _).le
  · refine (div_le_self (by positivity) (by linarith)).trans ?_
    rw [two_mul]
    exact add_le_add (exp_le_exp.mpr (neg_le_neg (min_le_left _ _)))
      (exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))

assert_kernel_only covariance_losses
assert_kernel_only covariance_bounds
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
