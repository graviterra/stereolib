import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorExposure
import Mathlib.Analysis.PSeries

/-!
# Clock thresholds for discriminating Langevin launches
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory GaussianBound
namespace Schedule
variable {ι : Type*} (S : Schedule ι) (x y : Phase ι)

def ratio (n : ℕ) : ℝ := S.a (n+1) / S.b (n+1)

def gain (i : ι) (n : ℕ) : ℝ :=
  (S.ratio n + S.decay i (n+1)) / S.noise i (n+1)

def memory (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, S.ratio k

lemma exposure_sq (i : ι) (n : ℕ) :
    S.exposure i n ^ 2 = S.gain i n ^ 2 * S.memory n ^ 2 := by
  rw [exposure, mul_pow, memory, ← Finset.prod_pow, ← Finset.prod_pow]
  simp [gain,ratio]

/-- The lower bound alone allows increasingly weak velocity kicks. -/
lemma visible_of_divergence (i : ι) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ S.gain i n ^ 2)
    (hd : ¬ Summable (fun n => S.memory n ^ 2)) : S.visible i := by
  intro hs
  apply hd
  apply (summable_mul_left_iff hc.ne').mp
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg hc.le (sq_nonneg _)) (fun n => ?_) hs
  rw [S.exposure_sq]
  exact mul_le_mul_of_nonneg_right (h n) (sq_nonneg _)

theorem timing (i : ι) {c C : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ S.gain i n ^ 2 ∧ S.gain i n ^ 2 ≤ C) :
    S.visible i ↔ ¬ Summable (fun n => S.memory n ^ 2) := by

  refine ⟨fun hv hs => hv ?_, S.visible_of_divergence i hc (fun n => (h n).1)⟩
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (hs.mul_left C)
  rw [S.exposure_sq]
  exact mul_le_mul_of_nonneg_right (h n).2 (sq_nonneg _)

lemma fixed_memory {r : ℝ} (hr : ∀ n, S.ratio n = r) :
    Summable (fun n => S.memory n ^ 2) ↔ |r| < 1 := by
  have he : (fun n => S.memory n ^ 2) = (fun n : ℕ => (r^2)^n) := by
    funext n
    simp only [memory, hr, Finset.prod_const, Finset.card_range]
    exact pow_right_comm r n 2
  rw [he]
  rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    sq_lt_one_iff_abs_lt_one]

/-- The midpoint itself belongs to the visible side of the transition. -/
theorem fixed_timing (i : ι) {r c C : ℝ} (hr : ∀ n, S.ratio n = r)
    (hc : 0 < c) (h : ∀ n, c ≤ S.gain i n ^ 2 ∧ S.gain i n ^ 2 ≤ C) :
    S.visible i ↔ 1 ≤ |r| := by
  rw [S.timing i hc h, S.fixed_memory hr, not_lt]

/-- In a centered split, no choice of preassigned positive step lengths cures
singularity if the velocity kick scales are bounded above and decay is nonnegative. -/
theorem centered_visible (i : ι) {K : ℝ} (hk : 0 < K)
    (he : ∀ n, S.a (n+1) = S.b (n+1)) (ha : ∀ n, 0 ≤ S.decay i (n+1))
    (hv : ∀ n, |S.noise i (n+1)| ≤ K) : S.visible i := by

  have hr (n) : S.ratio n = 1 := by rw [ratio, he, div_self (S.hb _)]
  refine S.visible_of_divergence i (c := 1/K^2) (by positivity) ?_ ?_
  · intro n
    rw [gain, hr, div_pow]
    refine div_le_div₀ (sq_nonneg _) ?_ (sq_pos_of_ne_zero (S.hn i _)) ?_
    · nlinarith [ha n]
    · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv n) 2
  · rw [S.fixed_memory hr]
    simp

assert_kernel_only exposure_sq
assert_kernel_only visible_of_divergence
assert_kernel_only timing
assert_kernel_only fixed_memory
assert_kernel_only fixed_timing
assert_kernel_only centered_visible

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
