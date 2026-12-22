import TetraStereo.Engine.RingRotorSplitStorageUnlimited
import TetraStereo.Engine.RingRotorSplitPower

/-! # The two polynomial thresholds for a telescoping drift schedule -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open Filter
variable {ι : Type*} {S : Schedule ι} (D : Device ι) {p s : ℝ}

def poly (S : Schedule ι) (p : ℝ) :=
  ∀ n : ℕ, S.a (n+1) / S.b (n+1) = (((n:ℝ)+1) / ((n:ℝ)+2)) ^ p

variable [Fintype ι] (H : CompactSteps S)
include H

lemma telescope (ha : poly S p) (n : ℕ) :
    |scale S n| = (S.b n / S.b 0) * ((n:ℝ)+1)^(-p) := by
  induction n with
  | zero => simp [scale,S.hb]
  | succ n ih =>
    have ht := H.step (n+1)
    have hb := H.second n
    have hh := H.second (n+1)
    have he := (div_eq_iff hh.ne').mp (ha n)
    rw [show scale S (n+1) = scale S n * -(S.a (n+1)/S.b n) from Finset.prod_range_succ _ _,
      abs_mul,abs_neg,abs_of_pos (div_pos ht hb),ih,he]
    rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1 = n+2 by ring,
      Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity),Real.rpow_neg (by positivity)]
    have h₀ := H.second 0
    field_simp

lemma polynomial_scale (ha : poly S p) : Power.Size (fun n => |scale S n|) p := by
  have h₀ := H.second 0
  have hh := H.hhi
  have hl := H.hlo
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_add 1
  rw [add_zero] at ht
  have hc : ContinuousAt (fun x : ℝ => x^(-p)) 1 := by fun_prop (disch := norm_num)
  have he := hc.tendsto.comp ht
  simp only [Function.comp_def,Real.one_rpow] at he
  refine ⟨(H.lo / S.b 0) * (1/2),(H.hi / S.b 0) * 2,by positivity,by positivity,?_⟩
  filter_upwards [he.eventually (le_mem_nhds (by norm_num : (1/2:ℝ) < 1)),
    he.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),eventually_gt_atTop 0] with n hn hu hpos
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hpos
  rw [telescope H ha,show (n:ℝ)+1 = (1+(n:ℝ)⁻¹) * n by field_simp,
    Real.mul_rpow (by positivity) hn'.le,← mul_assoc]
  have hk := H.b n
  have hbn := H.second n
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right hk.1 h₀.le) hn (by norm_num) (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right hk.2 h₀.le) hu (by positivity) (by positivity)) (by positivity)

theorem energy_phase (ha : poly S p) :
    Summable (fun n => scale S (n+1)^2) ↔ 1/2 < p := by
  have he := ((polynomial_scale H ha).power (by norm_num : (0:ℝ) ≤ 2)).summable_iff
  simp only [Real.rpow_two,sq_abs] at he
  rw [← summable_nat_add_iff 1] at he
  rw [he]
  constructor <;> intro h <;> linarith

theorem width_phase (ha : poly S p) (hδ : Power.Size (fun n => D.mesh (n-1)) s) :
    Summable (D.weight S) ↔ 1+p < s := by
  have he := (hδ.div (polynomial_scale H ha)).summable_iff
  rw [← summable_nat_add_iff 1] at he
  simp only [Nat.add_sub_cancel] at he
  exact he.trans (by constructor <;> intro h <;> linarith)

assert_kernel_only energy_phase
assert_kernel_only width_phase

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
