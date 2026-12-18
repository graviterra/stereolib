import TetraStereo.Combinatorics.UniversalMolClarSamplingVariance

/-! # Simultaneous mean-square error of any finite family of complex estimators -/
namespace TetraStereo.Clar.Sampling
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {Y : Type*} [Fintype Y] {p : Y → ℝ} {j n : ℕ} {w : Y → ℂ} {μ : ℂ} {K : ℝ}

def estimate (w : Y → ℂ) (y : Fin n → Y) := (∑ i, w (y i)) / n

omit [Fintype Y] in
theorem divided (pos : 0 < n) (w : Y → ℂ) (μ : ℂ) (y : Fin n → Y) :
    ‖estimate w y - μ‖ ^ 2 = ‖offset w μ y‖ ^ 2 / (n : ℝ)^2 := by
  have e : estimate w y - μ = offset w μ y / n := by
    rw [estimate,offset,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sub_div,mul_div_cancel_left₀ μ (by exact_mod_cast pos.ne' : (n:ℂ) ≠ 0)]
  rw [e,norm_div,Complex.norm_natCast,div_pow]

theorem error (h : Law p) (r : mean p w = μ) (b : ∀ z, ‖w z‖ ≤ K) (pos : 0 < n) :
    (∑ y, iid p n y * ‖estimate w y - μ‖ ^ 2) ≤ K ^ 2 / n := by
  simp only [divided pos,←mul_div_assoc,←sum_div]
  exact (div_le_div_of_nonneg_right (variance h r b n) (sq_nonneg _)).trans
    (le_of_eq (by field_simp))

variable {D : Type*} [Fintype D] {W : D → Y → ℂ} {t : D → ℂ}

def loss (W : D → Y → ℂ) (t : D → ℂ) (y : Fin n → Y) :=
  ∑ d, ‖estimate (W d) y - t d‖

theorem risk (h : Law p) (r : ∀ d, mean p (W d) = t d) (b : ∀ d z, ‖W d z‖ ≤ K)
    (pos : 0 < n) :
    (∑ y, iid p n y * loss W t y ^ 2) ≤ (Fintype.card D : ℝ) ^ 2 * K ^ 2 / n := by
  have l (y : Fin n → Y) :
      loss W t y ^ 2 ≤ Fintype.card D * (∑ d, ‖estimate (W d) y - t d‖ ^ 2) := by
    simpa [loss] using sum_mul_sq_le_sq_mul_sq (univ : Finset D)
      (fun _ => (1:ℝ)) (fun d => ‖estimate (W d) y - t d‖)
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (l y) ((h.product n).nonneg y)).trans ?_
  simp only [mul_left_comm _ (Fintype.card D : ℝ),←mul_sum]
  conv_lhs => arg 2; simp only [mul_sum]
  rw [sum_comm]
  have g := sum_le_sum (s := univ) (fun d _ => error h (r d) (b d) pos)
  rw [sum_const,card_univ,nsmul_eq_mul] at g
  refine (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (Fintype.card D))).trans ?_
  exact le_of_eq (by ring)

assert_kernel_only error
assert_kernel_only risk
end
end TetraStereo.Clar.Sampling
