import TetraStereo.Engine.RingRotorSplitMatrixEnergy

/-! # The squared length times the exponential turn energy has a positive limit -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

namespace Guide
variable {G : Guide ρ δ} {m : ℕ} (hm : G.Ready m)
include hm

theorem theta_small : Tendsto (theta ρ δ m) atTop (𝓝 0) := by
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact lag_bound hm n) G.small

theorem loss_summable :
    Summable (fun n => log (factor ρ (theta ρ δ m n)) + (1-ρ^2)*linear ρ δ n^2) := by
  obtain ⟨D,_,hd⟩ := tracking hm
  refine (G.summ.mul_left (3+2*D)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  let x := theta ρ δ m n
  let y := linear ρ δ n
  have hx : |x| ≤ G.g n := lag_bound hm n
  have hy : |y| ≤ G.g n := G.linear_bound n
  have hf := (factor_gap G.hρ G.hr (hx.trans (hm n hn).1)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 4) (by norm_num))
  have hh : |y^2-x^2| ≤ D*G.g n^3*(G.g n + G.g n) := by
    rw [sq_sub_sq,abs_mul,abs_sub_comm,mul_comm |y+x|]
    exact mul_le_mul (hd n hn) ((abs_add_le _ _).trans (add_le_add hy hx))
      (abs_nonneg _) ((abs_nonneg _).trans (hd n hn))
  have hρ : |1-ρ^2| ≤ 1 := by
    have hρ := G.hρ
    have hr := G.hr
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  rw [Real.norm_eq_abs]
  change |log (factor ρ x) + (1-ρ^2)*y^2| ≤ _
  rw [show log (factor ρ x) + (1-ρ^2)*y^2 = (log (factor ρ x) + (1-ρ^2)*x^2) +
    (1-ρ^2)*(y^2-x^2) by ring]
  refine (abs_add_le _ _).trans (le_trans (add_le_add hf ?_) (by
    exact le_of_eq (show 3*G.g n^4 + D*G.g n^3*(G.g n + G.g n) = (3+2*D)*G.g n^4 by ring)))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hρ).trans hh

theorem asymptotic {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (h : ∀ n, m ≤ n → v (n+1) / v n = factor ρ (theta ρ δ m n)) :
    ∃ c > 0, Tendsto (fun n => v n / exp (-energy ρ δ n)) atTop (𝓝 c) := by
  have he : Summable (fun n => (log (v (n+1)) - log (v n)) + (1-ρ^2)*linear ρ δ n^2) := by
    apply (loss_summable hm).congr_atTop
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [← h n hn,log_div (hv _).ne' (hv _).ne']
  have hl : Tendsto (linear ρ δ) atTop (𝓝 0) := by
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact G.linear_bound n) G.small
  have ht := ((he.hasSum.tendsto_sum_nat.add_const (log (v 0))).add (hl.pow 2)).rexp
  refine ⟨_,exp_pos _,ht.congr fun n => ?_⟩
  rw [sum_add_distrib,sum_range_sub (fun j => log (v j)),energy_identity]
  rw [show log (v n) - log (v 0) + (∑ x ∈ range n, (1-ρ^2)*linear ρ δ x^2) +
    log (v 0) + linear ρ δ n^2 =
    log (v n) + ((∑ x ∈ range n, (1-ρ^2)*linear ρ δ x^2) + linear ρ δ n^2) by ring,
    exp_add,exp_log (hv _),exp_neg,div_inv_eq_mul]

assert_kernel_only asymptotic
end Guide
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
