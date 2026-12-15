import Mathlib.Tactic.FinCases
import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.Tactic.LinearCombination

/-!
# A stable local frame without normalizing a small determinant

Write g = A − X, and u,v for consecutive steps. If the six local
squared lengths and signed inner products have errors at most δ²,
then v−u/3 lies within δ/10 of the correctly signed, scaled normal
to g−(v−u)/2 and u. The same statement works from the opposite end.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section
open scoped InnerProductSpace

def cp (u v : V) : V :=
  !₂[u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]

private theorem ip (u v : V) :
    ⟪u,v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem cp_sub (u v w : V) : cp (u-v) w = cp u w - cp v w := by
  ext i
  fin_cases i <;> simp [cp] <;> ring

theorem cp_norm (u v : V) : ‖cp u v‖^2 + ⟪u,v⟫_ℝ^2 = ‖u‖^2 * ‖v‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, ip]
  simp [cp]
  ring

theorem cp_le (u v : V) : ‖cp u v‖ ≤ ‖u‖ * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [cp_norm u v, sq_nonneg ⟪u,v⟫_ℝ]

theorem triple_cp (f w u : V) :
    cp f (cp w u) = ⟪f,u⟫_ℝ • w - ⟪f,w⟫_ℝ • u := by
  ext i
  fin_cases i <;> simp [cp, ip] <;> ring

theorem forward_det (u v g : V) :
    ⟪v - (1/3:ℝ) • u, cp (g - (1/2:ℝ) • (v-u)) u⟫_ℝ = det u v g := by
  simp [ip, cp, det]
  ring

theorem backward_det (u v g : V) :
    ⟪(1/3:ℝ) • v - u, cp (g - (1/2:ℝ) • (v-u)) v⟫_ℝ = det u v g := by
  simp [ip, cp, det]
  ring

def coeff : ℝ := Real.sqrt (4/3)

theorem coeff_sq : coeff^2 = 4/3 := Real.sq_sqrt (by norm_num)
theorem coeff_ge : 0 ≤ coeff := Real.sqrt_nonneg _
theorem coeff_le : coeff ≤ 7/6 := by nlinarith only [coeff_sq]

def sense (b : Bool) : ℝ := if b then coeff else -coeff

theorem sense_sq (b : Bool) : sense b ^ 2 = 4/3 := by
  cases b <;> simp [sense, coeff_sq]

theorem sense_abs (b : Bool) : |sense b| = coeff := by
  cases b <;> simp [sense, abs_of_nonneg coeff_ge]

/-- A difference of squares controls the small error without a division. -/
private theorem product_formula (f n : V) (b : Bool) :
    ‖f - sense b • n‖^2 * (‖f‖^2 + 4/3 * ‖n‖^2 + 2 * sense b * ⟪f,n⟫_ℝ) =
    (‖f‖^2 - 4/3 * ‖n‖^2)^2 + 16/3 * ‖cp f n‖^2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, sense_sq]
  linear_combination -16/3 * cp_norm f n - 4 * ⟪f,n⟫_ℝ^2 * sense_sq b

theorem normal_approx {f n : V} {δ : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ 1/1000)
    (hf : |‖f‖^2 - 8/9| ≤ 2*δ^2) (hn : |‖n‖^2 - 2/3| ≤ 6*δ^2)
    (hc : ‖cp f n‖ ≤ 8*δ^2) :
    ‖f - sense (decide (0 < ⟪f,n⟫_ℝ)) • n‖ ≤ δ/10 := by
  let b := decide (0 < ⟪f,n⟫_ℝ)
  have sign : 0 ≤ sense b * ⟪f,n⟫_ℝ := by
    by_cases hp : 0 < ⟪f,n⟫_ℝ
    · simpa only [b, sense, decide_eq_true hp, if_true] using mul_nonneg coeff_ge hp.le
    · have hneg : b = false := decide_eq_false hp
      rw [hneg]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr coeff_ge) (not_lt.mp hp)
  have hu : δ^2 ≤ (1/1000:ℝ)^2 := pow_le_pow_left₀ hd ht 2
  obtain ⟨a₁,a₂⟩ := abs_le.mp hf
  obtain ⟨b₁,b₂⟩ := abs_le.mp hn
  have hdiff : |‖f‖^2 - 4/3 * ‖n‖^2| ≤ 10*δ^2 := by
    rw [abs_le]; constructor <;> linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  rw [sq_abs] at hsq
  have hg : 1 ≤ ‖f‖^2 + 4/3 * ‖n‖^2 + 2 * sense b * ⟪f,n⟫_ℝ := by
    linarith only [a₁,b₁,hu,sign]
  have hprod := mul_le_mul_of_nonneg_left hg (sq_nonneg ‖f - sense b • n‖)
  rw [mul_one,product_formula] at hprod
  apply le_of_sq_le_sq _ (by positivity)
  change ‖f - sense b • n‖^2 ≤ _
  linarith only [hprod,hsq,pow_le_pow_left₀ (norm_nonneg _) hc 2,
    mul_le_mul_of_nonneg_left hu (sq_nonneg δ),sq_nonneg δ]

end

end TetraStereo.Combinatorics.HexagonStrip
