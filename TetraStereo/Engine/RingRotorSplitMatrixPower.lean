import TetraStereo.Engine.RingRotorSplitMatrixBalance
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Sharp power and logarithmic equivalents for information denominators -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

open Asymptotics

variable {w : ℕ → ℝ} {p A : ℝ}

def series (w : ℕ → ℝ) (N : ℕ) := ∑ j ∈ range N, w j

lemma weight_power {ρ c : ℝ} {φ : ℕ → ℝ}
    (ht : Tendsto (fun n : ℕ => energy ρ (changeAngle φ) n - p*log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => weight ρ φ n / (n:ℝ)^(-p)) atTop (𝓝 (exp (-c))) := by
  refine ht.neg.rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [weight,Real.rpow_def_of_pos (Nat.cast_pos.mpr hn),← exp_sub]
  congr 1
  ring

lemma power_criterion (ha : 0 < A)
    (h : Tendsto (fun n : ℕ => w n/(n:ℝ)^(-p)) atTop (𝓝 A)) :
    Summable w ↔ 1 < p := by
  have he : w ~[atTop] (fun n : ℕ => (n:ℝ)^(-p)*A) := by
    have hz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-p)*A ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn using (show 0 < (n:ℝ)^(-p)*A by positivity).ne'
    rw [isEquivalent_iff_tendsto_one hz]
    have ht := h.div_const A
    rw [div_self ha.ne'] at ht
    exact ht.congr fun n => by simp only [Pi.div_apply,div_eq_mul_inv,mul_inv]; ring
  rw [_root_.IsEquivalent.summable_iff_nat he,summable_mul_right_iff ha.ne',Real.summable_nat_rpow]
  exact neg_lt_neg_iff

def gain (p : ℝ) (n : ℕ) := ((n+1:ℕ):ℝ)^(1-p) - (n:ℝ)^(1-p)

lemma gain_limit (p : ℝ) :
    Tendsto (fun n : ℕ => gain p n/(n:ℝ)^(-p)) atTop (𝓝 (1-p)) := by
  have hh := (Real.hasDerivAt_rpow_const (p := 1-p) (Or.inl one_ne_zero)).tendsto_slope_zero_right
  have hz : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop,
      (eventually_gt_atTop 0).mono (fun _ h => Set.mem_Ioi.mpr (inv_pos.mpr (Nat.cast_pos.mpr h)))⟩
  simp only [Real.one_rpow,mul_one] at hh
  refine (hh.comp hz).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := (Nat.cast_pos (α := ℝ)).mpr hn
  simp only [Function.comp_apply,inv_inv,smul_eq_mul,gain,Nat.cast_add,Nat.cast_one]
  have he : (n:ℝ)+1 = (n:ℝ)*(1+(n:ℝ)⁻¹) := by field_simp
  rw [he,Real.mul_rpow h.le (by positivity),
    show 1-p = -p+1 by ring,Real.rpow_add_one h.ne' (y := -p)]
  have hp : 0 < (n:ℝ)^(-p) := by positivity
  field_simp

theorem power_growth (hw : ∀ n, 0 < w n) (ha : 0 < A)
    (h : Tendsto (fun n : ℕ => w n/(n:ℝ)^(-p)) atTop (𝓝 A)) (hp : p < 1) :
    Tendsto (fun n : ℕ => series w n / (n:ℝ)^(1-p)) atTop (𝓝 (A/(1-p))) := by
  have hd := mt (power_criterion ha h).mp (not_lt.mpr hp.le)
  have hr : Tendsto (fun n => gain p n / w n) atTop (𝓝 ((1-p)/A)) := by
    refine ((gain_limit p).div h ha.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hh : 0 < (n:ℝ)^(-p) := by positivity
    rw [Pi.div_apply,div_div_div_comm,div_self hh.ne',div_one]
  have ht := (prefix_ratio hw hd hr).inv₀ (div_ne_zero (sub_pos.mpr hp).ne' ha.ne')
  rw [inv_div] at ht
  refine ht.congr fun n => ?_
  unfold gain
  rw [inv_div,sum_range_sub (fun i : ℕ => (i:ℝ)^(1-p)),Nat.cast_zero,
    Real.zero_rpow (sub_pos.mpr hp).ne',sub_zero]
  rfl

theorem logarithmic_growth (hw : ∀ n, 0 < w n) (ha : 0 < A)
    (h : Tendsto (fun n : ℕ => w n/(n:ℝ)^(-(1:ℝ))) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => series w n / log n) atTop (𝓝 A) := by
  have hd := mt (power_criterion ha h).mp (lt_irrefl _)
  have hl := tendsto_harmonic_sub_log.div_atTop (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh : Tendsto (fun n : ℕ => (harmonic n:ℝ)/log n) atTop (𝓝 1) := by
    have ht := hl.add_const 1
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hp : 0 < log n := Real.log_pos (by exact_mod_cast hn)
    rw [Function.comp_apply,sub_div,div_self hp.ne',sub_add_cancel]
  have hn : Tendsto (fun n : ℕ => (n:ℝ) / ((n:ℝ)+1)) atTop (𝓝 1) := by
    have he := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    have ht := he.const_sub 1
    rw [sub_zero] at ht
    exact ht.congr fun n => by field_simp; ring
  have hu : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ / w n) atTop (𝓝 A⁻¹) := by
    have ht := hn.mul (h.inv₀ ha.ne')
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hpos
    have hw' := hw n
    simp only [Real.rpow_neg_one]
    field_simp
  have ht := (prefix_ratio hw hd hu).inv₀ (inv_ne_zero ha.ne')
  have he := ht.mul hh
  rw [inv_inv,mul_one] at he
  refine he.congr' ?_
  have heq (n : ℕ) : ∑ j ∈ range n, ((j:ℝ)+1)⁻¹ = (harmonic n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,harmonic_succ]; push_cast; rfl
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hp : 0 < (harmonic n:ℝ) := by
    rw [← heq]
    exact sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr hn'.ne')
  rw [inv_div,heq,div_mul_div_cancel₀ hp.ne']
  rfl

assert_kernel_only logarithmic_growth
assert_kernel_only power_criterion
assert_kernel_only power_growth
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
