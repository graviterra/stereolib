import TetraStereo.Engine.RingRotorSplitStorageReading

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

/-- Width may be taken as the cell radius in the sup norm.
Only the upper Lipschitz bound is needed for recovery of the corrected statistic. -/
structure Budget (S : Schedule ι) where
  regular : S.Regular
  drift : ∀ n, S.a n ≠ 0
  decay : ∀ i n, 0 ≤ damp S i n
  width : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ width n
  C : ℝ
  hC : 0 ≤ C
  ratio : ∀ n, |scale S (n+2)| ≤ C * |scale S (n+1)|
  noise : ∀ i n, |size S i n| ≤ C
  lip : ∀ n x y, ‖frame S n x - frame S n y‖ ≤ C * ‖x - y‖
  finite : Summable (fun n => width n / |scale S (n+1)|)
  energy : ¬ Summable (fun n => scale S (n+1) ^ 2)

namespace Budget
variable (B : Budget S)

def radius (n : ℕ) := B.width n / |scale S (n+1)|

def Fits (q r : Record ι) := ∀ n, ‖q n - r n‖ ≤ B.width n

lemma radius_nn (n : ℕ) : 0 ≤ B.radius n := div_nonneg (B.nonneg _) (abs_nonneg _)

include B in
lemma charge (i : ι) : ¬ Summable (fun n => load S i n ^ 2) := by
  intro h
  apply B.energy
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (h.mul_left (B.C^2))
  have he : load S i n * size S i n = amplitudeCell S i n :=
    div_mul_cancel₀ _ (mul_ne_zero (S.hb _) (S.hn _ _))
  have hx : |scale S (n+1)| ≤ B.C * |load S i n| := by
    calc
      _ ≤ |amplitudeCell S i n| := by
        rw [amplitudeCell,abs_mul,abs_of_nonneg (add_nonneg zero_le_one (B.decay i n))]
        exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (B.decay _ _))
      _ = |size S i n| * |load S i n| := by rw [← he,abs_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (B.noise _ _) (abs_nonneg _)
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2

lemma bound {q r : Record ι} (h : B.Fits q r) (n : ℕ) :
    ‖correction S q r n‖ ≤ B.C * B.radius n := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg B.hC (B.radius_nn n))).mpr fun i => ?_
  simp only [Real.norm_eq_abs,correction,Pi.sub_apply,term,← sub_div,abs_div,radius,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have hh := norm_le_pi_norm (frame S n (q n) - frame S n (r n)) i
  rw [Real.norm_eq_abs] at hh
  exact hh.trans ((B.lip n _ _).trans (mul_le_mul_of_nonneg_left (h n) B.hC))

lemma series {q r : Record ι} (h : B.Fits q r) : Summable (correction S q r) :=
  Summable.of_norm_bounded (B.finite.mul_left B.C) (B.bound h)

lemma endpoint {q r : Record ι} (h : B.Fits q r) (i : ι) (n : ℕ) :
    |localError S i q r n| ≤ B.C * B.radius (n+1) + B.radius n := by
  have hd := B.decay i n
  have hx := abs_pos.mpr (scale_ne S B.drift (n+1))
  have hi (m : ℕ) : |r m i - q m i| ≤ B.width m := by
    rw [abs_sub_comm]
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (norm_le_pi_norm (q m - r m) i).trans (h m)
  have hb (m) : B.radius m * |scale S (m+1)| = B.width m :=
    div_mul_cancel₀ _ (abs_pos.mpr (scale_ne S B.drift _)).ne'
  rw [localError,abs_div,amplitudeCell,abs_mul,abs_of_nonneg (add_nonneg zero_le_one hd),
    div_le_iff₀ (by positivity)]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hd]
  have h₁ := mul_le_mul_of_nonneg_left (B.ratio n) (B.radius_nn (n+1))
  rw [hb] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hi n) hd
  rw [← hb n] at h₂
  have h₃ : 0 ≤ B.C * B.radius (n+1) * damp S i n * |scale S (n+1)| :=
    mul_nonneg (mul_nonneg (mul_nonneg B.hC (B.radius_nn _)) hd) hx.le
  linarith only [h₁,h₂,h₃,hi (n+1),mul_nonneg (B.radius_nn n) hx.le]

lemma vanishes {q r : Record ι} (h : B.Fits q r) (i : ι) :
    Tendsto (localError S i q r) atTop (𝓝 0) := by
  have ht : Tendsto B.radius atTop (𝓝 0) := B.finite.tendsto_atTop_zero
  have hh := ((ht.comp (tendsto_add_atTop_nat 1)).const_mul B.C).add ht
  rw [mul_zero,zero_add] at hh
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact B.endpoint h i n) hh

assert_kernel_only charge
assert_kernel_only series
assert_kernel_only vanishes
end Budget
end TetraStereo.Engine.RingSaddle.Split.Storage
