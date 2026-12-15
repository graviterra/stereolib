import TetraStereo.Combinatorics.UniversalGuardDigits
import TetraStereo.Combinatorics.UniversalGuardFarey

/-!
# Reaching the decimal digit bound

At precision d the length and its reciprocal both terminate whenever
the exponents fit within d. One more place suffices to halve their
difference, giving the critical tilt at that same precision.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge

theorem grid_pair {a b d : ℕ} (ha : a ≤ d) (hb : b ≤ d) :
    Grid d (ratio a b) ∧ Grid d (ratio a b)⁻¹ := by
  unfold ratio
  rw [zpow_natCast,zpow_natCast,inv_div]
  constructor
  · refine ⟨2^a*2^d*5^(d-b), ?_⟩
    push_cast
    rw [show (10:ℝ) = 2*5 by norm_num,mul_pow,
      show (5:ℝ)^d = 5^b * 5^(d-b) by rw [← pow_add,Nat.add_sub_of_le hb]]
    field_simp
  refine ⟨5^b*5^d*2^(d-a), ?_⟩
  push_cast
  rw [show (10:ℝ) = 2*5 by norm_num,mul_pow,
    show (2:ℝ)^d = 2^a * 2^(d-a) by rw [← pow_add,Nat.add_sub_of_le ha]]
  field_simp

theorem grid_step {d : ℕ} {r : ℝ} (lo : 0 < r) (hi : r < 1)
    (hr : Grid d r) (hu : Grid d r⁻¹) :
    Grid (d+1) r ∧ Grid (d+1) (critical r) := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hu
  have g : r ≤ r⁻¹ := by rw [← one_div,le_div_iff₀ lo]; nlinarith
  have h : x ≤ y := by
    have z : (x:ℝ) ≤ y := by
      rw [← hx,← hy]
      exact mul_le_mul_of_nonneg_right g (by positivity)
    exact_mod_cast z
  have eq : critical r = (r⁻¹-r)*(1/2) := by unfold critical; field_simp
  constructor
  · exact ⟨x*10,by rw [pow_succ,← mul_assoc,hx]; push_cast; rfl⟩
  refine ⟨(y-x)*5,?_⟩
  rw [eq,pow_succ,Nat.cast_mul,Nat.cast_sub h,← hx,← hy]
  norm_num
  ring

theorem attainable {a b D : ℕ} {r : ℝ} (hb : 0 < b) (ba : b < a) (lim : a < D)
    (lo : 0 < r) (hi : r < 1) (e : r = ratio a b ∨ r⁻¹ = ratio a b) :
    Grid D r ∧ Grid D (critical r) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hb.trans (ba.trans lim)).ne'
  have both := grid_pair (Nat.le_of_lt_succ lim) (Nat.le_of_lt_succ (ba.trans lim))
  rcases e with h|h
  · rw [← h] at both
    exact grid_step lo hi both.1 both.2
  rw [← h,inv_inv] at both
  exact grid_step lo hi both.2 both.1

assert_kernel_only grid_pair
assert_kernel_only grid_step
assert_kernel_only attainable
end TetraStereo.Combinatorics.Universal.Guard.Bridge
