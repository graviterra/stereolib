import TetraStereo.Engine.RingRotorSplitPower

/-!
# The rotation and reporting exponents

No individual laboratory component need be bounded away from zero.
The maximum component controls the sum of the two scalar costs.
A second independent series controls accumulation of recording errors.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Power
open Filter

variable {p q κ r : ℝ} {t u s m : ℕ → ℝ}

theorem cost_abs (κ s t : ℝ) : cost κ s |t| = cost κ s t := by simp [cost]

theorem cost_mono {s t u : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 2)
    (hs : 0 ≤ s) (h : |t| ≤ |u|) : cost κ s t ≤ cost κ s u := by
  by_cases ht : t = 0
  · simpa [ht,cost] using cost_nonneg hs κ u
  have h₁ := abs_pos.mpr ht
  have h₂ := h₁.trans_le h
  have ht' := add_pos_of_nonneg_of_pos hs h₁
  have hu' := add_pos_of_nonneg_of_pos hs h₂
  have hh : |t| / (s+|t|) ≤ |u| / (s+|u|) := by
    rw [div_le_div_iff₀ ht' hu']
    nlinarith [mul_le_mul_of_nonneg_left h hs]
  have he {x : ℝ} (hx : 0 < |x|) :
      cost κ s x = |x|^κ * (|x| / (s+|x|))^(2-κ) := by
    rw [cost,Real.div_rpow hx.le (by positivity),← mul_div_assoc,← Real.rpow_add hx]
    simp
  rw [he h₁,he h₂]
  exact mul_le_mul (Real.rpow_le_rpow h₁.le h hk)
    (Real.rpow_le_rpow (by positivity) hh (sub_nonneg.mpr hk')) (by positivity) (by positivity)

theorem two_rows {s t u : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 2) (hs : 0 ≤ s) :
    cost κ s (max |t| |u|) ≤ cost κ s t + cost κ s u ∧
    cost κ s t + cost κ s u ≤ 2 * cost κ s (max |t| |u|) := by
  have ht := cost_nonneg hs κ t
  have hu := cost_nonneg hs κ u
  rcases le_total |t| |u| with h|h
  · rw [max_eq_right h,cost_abs]
    exact ⟨le_add_of_nonneg_left ht,by linarith [cost_mono hk hk' hs h]⟩
  · rw [max_eq_left h,cost_abs]
    exact ⟨le_add_of_nonneg_right hu,by linarith [cost_mono hk hk' hs h]⟩

theorem pair_transfer {a : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 2)
    (h : Size (fun n => cost κ (s n) (max |t n| |u n|)) a) (hs : ∀ n, 0 ≤ s n) :
    Size (fun n => cost κ (s n) (t n) + cost κ (s n) (u n)) a := by
  apply h.transfer one_pos two_pos
  exact Eventually.of_forall (fun n => by rw [one_mul]; exact two_rows hk hk' (hs n))

theorem max_abs_size (ht : Size (fun n => max |t n| |u n|) p) :
    Size (fun n => abs (max |t n| |u n|)) p := by
  have he (n : ℕ) : abs (max |t n| |u n|) = max |t n| |u n| :=
    abs_of_nonneg (le_max_of_le_left (abs_nonneg _))
  simpa only [he] using ht

/-- Two laboratory rows may take turns being the larger component. -/
theorem joint_two_rows (hk : 0 < κ) (hk' : κ ≤ 2)
    (ht : Size (fun n => max |t n| |u n|) (p/2)) (hs : Size s q) (hs' : ∀ n, 0 ≤ s n) :
    Diverges (fun n => cost κ (s n) (t n) + cost κ (s n) (u n)) ↔
      p ≤ min (2/κ) (1+(2-κ)*q) := by
  have he := pair_transfer hk.le hk' (smoothed_size hk' (max_abs_size ht) hs) hs'
  rw [he.diverges_iff (fun n =>
    add_nonneg (cost_nonneg (hs' n) _ _) (cost_nonneg (hs' n) _ _)),
    max_le_iff,le_min_iff,le_div_iff₀ hk]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem joint_two_rows_unsmoothed (hk : 0 < κ) (hk' : κ ≤ 2)
    (ht : Size (fun n => max |t n| |u n|) (p/2)) :
    Diverges (fun n => cost κ 0 (t n) + cost κ 0 (u n)) ↔ p ≤ 2/κ := by
  have he := pair_transfer (s := fun _ => 0) hk.le hk'
    (unsmoothed_size hk' (max_abs_size ht)) (fun _ => le_rfl)
  rw [he.diverges_iff (fun n =>
    add_nonneg (cost_nonneg le_rfl _ _) (cost_nonneg le_rfl _ _)),le_div_iff₀ hk]
  constructor <;> intro h <;> linarith

/-- At κ=2 the comparison scale is exactly the squared Gaussian shift. -/
theorem gaussian_two_rows (ht : Size (fun n => max |t n| |u n|) (p/2)) :
    Diverges (fun n => (t n)^2 + (u n)^2) ↔ p ≤ 1 := by
  simpa [cost] using joint_two_rows_unsmoothed (by norm_num : (0:ℝ) < 2) le_rfl ht

theorem recording (hm : Size m r) :
    Summable (fun n => m n * (n:ℝ)^(p/2)) ↔ p < 2*(r-1) := by
  have h := hm.div (Size.exact_power (p/2))
  have he : Size (fun n => m n * (n:ℝ)^(p/2)) (r-p/2) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _),div_inv_eq_mul] using h
  rw [he.summable_iff]
  constructor <;> intro h' <;> linarith

/-- The deterministic joint phase has one closed and one open boundary. -/
theorem joint_criterion (hk : 0 < κ) (hk' : κ ≤ 2)
    (ht : Size (fun n => max |t n| |u n|) (p/2))
    (hs : Size s q) (hs' : ∀ n, 0 ≤ s n) (hm : Size m r) :
    (Diverges (fun n => cost κ (s n) (t n) + cost κ (s n) (u n)) ∧
      Summable (fun n => m n * (n:ℝ)^(p/2))) ↔
    p ≤ min (2/κ) (1+(2-κ)*q) ∧ p < 2*(r-1) := by
  rw [joint_two_rows hk hk' ht hs hs',recording hm]

assert_kernel_only cost_abs
assert_kernel_only cost_mono
assert_kernel_only two_rows
assert_kernel_only pair_transfer
assert_kernel_only max_abs_size
assert_kernel_only joint_two_rows
assert_kernel_only joint_two_rows_unsmoothed
assert_kernel_only gaussian_two_rows
assert_kernel_only recording
assert_kernel_only joint_criterion

end TetraStereo.Engine.RingSaddle.Power
end
