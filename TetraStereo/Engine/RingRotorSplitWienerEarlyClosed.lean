import TetraStereo.Engine.RingRotorSplitWienerEarlyMean

/-!
# Closed transform of the earlier extremum
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ}

theorem Process.early_integrable (H : Process μ ℱ B) :
    Integrable (unitEarlier B) μ := by
  refine (H.range_square zero_le_one).1.mono' H.early_meas.aestronglyMeasurable ?_
  filter_upwards [H.path,H.greatest,H.read_early] with ω hp he hr
  obtain ⟨r,hh⟩ := he
  rw [Real.norm_eq_abs,abs_of_nonneg hr.2,unitEarlier,(hp.last_turn hh).1]
  exact hp.hit_mono hh.1.1.2.le

theorem earlier_antiderivative {k : ℝ} (hk : 0 < k) :
    (∫ r in Ioc (0:ℝ) 1, 2/(1+cosh (k*r))) = 2*tanh (k/2)/k := by
  let F := fun r => (2/k)*((exp (k*r)-1)/(exp (k*r)+1))
  have hd (r : ℝ) : HasDerivAt F (2/(1+cosh (k*r))) r := by
    have he := ((hasDerivAt_id' r).const_mul k).exp
    have hf := (((he.sub_const 1).div (he.add_const 1)
      (show exp (k*r)+1 ≠ 0 by positivity))).const_mul (2/k)
    convert hf using 1
    rw [cosh_eq,exp_neg]
    field_simp
    ring
  have ht : tanh (k/2) = (exp k-1)/(exp k+1) := by
    rw [tanh_eq,exp_neg,show exp k = exp (k/2)^2 by
      rw [sq,← exp_add,add_halves]]
    field_simp
  have hf : Continuous (fun r => 2/(1+cosh (k*r))) :=
    continuous_const.div (continuous_const.add (continuous_cosh.comp
      (continuous_const.mul continuous_id'))) (fun _ => by positivity)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun r _ => hd r)
      (hf.intervalIntegrable _ _),ht]
  simp only [F,mul_one,mul_zero,exp_zero,sub_self,zero_div,sub_zero]
  ring

theorem Process.early_closed (H : Process μ ℱ B) {s : ℝ} (hs : 0 < s) :
    (∫ ω, exp (-(s*unitEarlier B ω)) ∂μ) = 2*tanh (√(2*s)/2)/√(2*s) := by
  rw [H.early_laplace hs,earlier_antiderivative (by positivity)]

assert_kernel_only Process.early_closed
assert_kernel_only Process.early_integrable
end TetraStereo.Engine.RingSaddle.Wiener
