import TetraStereo.Engine.RingRotorSplitMatrixBell

/-! # The marked translation bound for arbitrarily small translations -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


open Power

def risk (s t : ℝ) :=
  if s ≤ |t| then ∫ x, gap (P.root 1) t x else
    (∫ x, gap (P.flank (s+|t|)) t x) +
    (∫ x, P.middle (s+|t|) x) * (∫ z, gap bell (t/s) z)

def fee := (P.price + 5*P.mass) * P.toll

lemma fee_nonneg : 0 ≤ P.fee := by
  exact mul_nonneg (add_nonneg P.price_pos.le (mul_nonneg (by norm_num) P.mass_pos.le)) P.toll_nonneg

lemma cost_identity {s t : ℝ} (h : 0 < s+|t|) :
    cost P.κ s t = (s+|t|)^P.κ * (t/(s+|t|))^2 := by
  rw [cost,rpow_sub h,rpow_two,div_div_eq_mul_div,div_pow,mul_div_assoc',mul_comm (t^2)]

lemma normal_small {s t : ℝ} (ht : |t| < s) :
    (∫ z, gap bell (t/s) z) ≤ (t/(s+|t|))^2 := by
  have hs := (abs_nonneg t).trans_lt ht
  have h : 0 < s+|t| := by positivity
  refine (normal_gap (t/s)).2.trans ?_
  rw [div_pow,div_pow]
  field_simp
  have hh := pow_le_pow_left₀ h.le (show s+|t| ≤ 2*s by linarith) 2
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

theorem small_loss {s t : ℝ} (ht : |t| < s) :
    P.risk s t ≤ P.fee * cost P.κ s t := by
  have hs := (abs_nonneg t).trans_lt ht
  have h : 0 < s+|t| := by positivity
  have hn := P.mass_pos
  have ho := P.toll_nonneg
  have hb := mul_le_mul (P.reserved h).2 (normal_small ht)
    (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)
  rw [risk,if_neg (not_le.mpr ht),fee,P.cost_identity h]
  exact (add_le_add (P.marked h (le_add_of_nonneg_left hs.le)).2 hb).trans_eq (by ring)

theorem large_loss {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ |t|) :
    P.risk s t ≤ (4 * (P.tariff * P.toll)) * cost P.κ s t := by
  rw [risk,if_pos ht]
  by_cases hz : t = 0
  · simp [hz,gap,cost]
  have h : 0 < s+|t| := by positivity
  have hu : 1 ≤ 4 * (t/(s+|t|))^2 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ h.le (show s+|t| ≤ 2*|t| by linarith) 2,sq_abs t]
  have hn := P.tariff_pos
  have ho := P.toll_nonneg
  rw [P.cost_identity h]
  refine (P.bare h (le_add_of_nonneg_left hs)).2.trans ?_
  convert mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (s+|t|)^P.κ * (P.tariff * P.toll)) using 1 <;> ring

theorem risk_bound {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    P.risk s t ≤ (P.fee + 4*(P.tariff * P.toll)) * cost P.κ s t := by
  have hc := cost_nonneg hs P.κ t
  rcases le_or_gt s |t| with ht|ht
  · exact (P.large_loss hs ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left P.fee_nonneg) hc)
  exact (P.small_loss ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (mul_nonneg P.tariff_pos.le P.toll_nonneg))) hc)

assert_kernel_only small_loss
assert_kernel_only large_loss
assert_kernel_only risk_bound
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
