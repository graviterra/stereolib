import TetraStereo.Engine.RingRotorSplitBiasNewCampbell

/-! # Expected contribution of the turns to log-likelihood curvature -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

def turnLoss (x r : ℝ) := 1 - (x*r)^2 * Fisher.h (x*r)
def infoNumber := (∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3) + 1/6
def curveCost (x : ℝ) (ω : BrownianPath) :=
  ∑' r : switches ω, turnLoss x r

theorem turnLoss_meas (x : ℝ) : Measurable (turnLoss x) := by
  unfold turnLoss Fisher.h
  have h : Measurable (fun r => sinh (x*r)) :=
    (continuous_sinh.comp (continuous_const.mul continuous_id)).measurable
  fun_prop

theorem turnLoss_bounds (hx : 0 < x) (hr : 0 < a) :
    0 ≤ turnLoss x a ∧ turnLoss x a ≤ (x*a)^2 := by
  have hy := mul_pos hx hr
  have hs := sinh_pos_iff.mpr hy
  have hp : (x*a)^2 * Fisher.h (x*a) ≤ 1 := by
    rw [Fisher.h,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hs)]
    nlinarith [self_le_sinh_iff.mpr hy.le]
  have hh := Fisher.xc_ge hy
  have he := mul_pow (x*a) (Fisher.c (x*a)) 2
  rw [Fisher.c_sq hy] at he
  have hh2 : 1 ≤ (x*a*Fisher.c (x*a))^2 := one_le_pow₀ hh
  exact ⟨sub_nonneg.mpr hp,by unfold turnLoss; linarith only [he,hh2]⟩

theorem info_gt : 1 < infoNumber := by
  have hp := Zeta.summable_cubes.le_tsum 0 (fun _ _ => by positivity)
  unfold infoNumber
  norm_num at hp ⊢
  linarith

theorem turnLoss_integral (hx : 0 < x) :
    (∫ r in Ioi 0, turnIntensity x r * turnLoss x r) = infoNumber - 1 := by
  have he : (fun r => turnIntensity x r * turnLoss x r) =
      fun r => x * Fisher.curvature (x*r) := by
    funext r
    unfold turnIntensity turnKernel turnLoss Fisher.curvature
    ring
  rw [he,integral_const_mul,integral_comp_mul_left_Ioi _ _ hx,mul_zero,smul_eq_mul,
    mul_inv_cancel_left₀ hx.ne']
  exact eq_sub_of_add_eq' Fisher.information_constant.1

theorem Process.loss_mass (P : Process μ ℱ B) (hx : 0 < x) :
    (∫⁻ ω, ENNReal.ofReal (curveCost x ω) ∂P.law x) = ENNReal.ofReal (infoNumber - 1) := by
  have hi : IntegrableOn (fun r => turnIntensity x r * turnLoss x r) (Ioi 0) :=
    Integrable.of_integral_ne_zero ((turnLoss_integral hx).trans_ne (sub_pos.mpr info_gt).ne')
  have hn : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ turnIntensity x r * turnLoss x r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (le_of_lt hr) (turnKernel_nonneg _ _)) (turnLoss_bounds hx hr).1
  rw [← turnLoss_integral hx,ofReal_integral_eq_lintegral_ofReal hi hn]
  refine Eq.trans ?_ ((P.campbell hx (turnLoss_meas x).ennreal_ofReal).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [P.full_square hx] with ω hw
    have hs : Summable (fun r : switches ω => turnLoss x r) :=
      Summable.of_nonneg_of_le (fun r => (turnLoss_bounds hx r.property.1).1)
        (fun r => (turnLoss_bounds hx r.property.1).2.trans_eq (mul_pow _ _ 2)) (hw.mul_left (x^2))
    exact ENNReal.ofReal_tsum_of_nonneg (fun r => (turnLoss_bounds hx r.property.1).1) hs
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have ht : 0 ≤ turnIntensity x r := mul_nonneg (le_of_lt hr) (turnKernel_nonneg _ _)
  rw [← turnIntensity_eq,ENNReal.ofReal_mul ht]

assert_kernel_only Process.loss_mass
end TetraStereo.Engine.RingSaddle.Wiener
