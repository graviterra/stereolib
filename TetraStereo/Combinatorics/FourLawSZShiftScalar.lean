import TetraStereo.Combinatorics.FourLawSZShift
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Field.ZMod

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {K : Type*} [Field K]

/-- Convolution of exponential generating functions, with no denominators. -/
def conv (f g : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ range (n+1), f i * g (n-i) * (n.choose i : K)

theorem comm (f g : ℕ → K) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self le, Nat.choose_symm le, mul_comm (g i)]

theorem exchange (X : Finset K) (n : ℕ) :
    (∑ i ∈ range (n+1), four X i (n-i) * (n.choose i : K)) =
    2 * (conv (B X) (D X) n - conv (C X) (C X) n) := by
  calc
    _ = conv (B X) (D X) n + conv (D X) (B X) n - 2*conv (C X) (C X) n := by
      unfold conv
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [four_expand]
      ring
    _ = _ := by rw [comm (D X)];ring

/-- Direct binomial form of the logarithmic midpoint identity. -/
theorem polarization {X Y : Finset K} (two : (2:K) ≠ 0) (pairs : B X = B Y) (n : ℕ) :
    conv (B X) (D X - D Y) n = conv (C X + C Y) (C X - C Y) n := by
  have ex := (exchange X n).symm.trans (swap X n)
  have ey := (exchange Y n).symm.trans (swap Y n)
  rw [← pairs] at ey
  have eq := ex.trans ey.symm
  have e := mul_left_cancel₀ two eq
  have split : conv (C X + C Y) (C X - C Y) n =
      conv (C X) (C X) n - conv (C Y) (C Y) n +
      (conv (C Y) (C X) n - conv (C X) (C Y) n) := by
    unfold conv
    simp only [Pi.add_apply, Pi.sub_apply, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [split, comm (C Y) (C X), sub_self, add_zero,
      show conv (B X) (D X-D Y) n = conv (B X) (D X) n - conv (B X) (D Y) n by
        simp only [conv, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]]
  linear_combination e

def Starts (f : ℕ → K) (r : ℕ) : Prop :=
  (∀ i < r, f i = 0) ∧ f r ≠ 0

theorem leading {f g : ℕ → K} {r j : ℕ} (hf : Starts f r) (hg : Starts g j)
    {n : ℕ} (hn : n ≤ r+j) :
    conv f g n = if n = r+j then f r * g j * ((r+j).choose r : K) else 0 := by
  unfold conv
  split
  · next e =>
      subst n
      rw [sum_eq_single_of_mem r (mem_range.mpr (by omega))]
      · rw [Nat.add_sub_cancel_left]
      · intro i hi h
        rw [mem_range] at hi
        by_cases t : i < r
        · rw [hf.1 _ t, zero_mul, zero_mul]
        rw [hg.1 _ (by omega), mul_zero, zero_mul]
  · next h =>
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      by_cases t : i < r
      · rw [hf.1 _ t, zero_mul, zero_mul]
      rw [hg.1 _ (by omega), mul_zero, zero_mul]

theorem atZero {f g : ℕ → K} {n : ℕ} (hg : ∀ i < n, g i = 0) :
    conv f g n = f 0 * g n := by
  unfold conv
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp
  · intro i ii hi
    rw [mem_range] at ii
    rw [hg _ (by omega), mul_zero, zero_mul]

/-- The first possible second-moment disagreement, including its coefficient. -/
theorem scalar {X Y : Finset K} (two : (2:K) ≠ 0) (pairs : B X = B Y)
    (unit : B X 0 ≠ 0) {r j : ℕ}
    (hr : Starts (C X + C Y) r) (hj : Starts (C X - C Y) j) :
    (∀ n < r+j, D X n = D Y n) ∧
    B X 0 * (D X (r+j)-D Y (r+j)) =
      (C X r + C Y r) * (C X j - C Y j) * ((r+j).choose r : K) := by
  have early (n : ℕ) (hn : n < r+j) : (D X-D Y) n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have t := polarization two pairs n
      rw [leading hr hj hn.le, if_neg hn.ne, atZero (fun i hi => ih i hi (lt_trans hi hn))] at t
      exact (mul_eq_zero.mp t).resolve_left unit
  have t := polarization two pairs (r+j)
  rw [leading hr hj le_rfl, if_pos rfl, atZero early] at t
  exact ⟨fun i hi => sub_eq_zero.mp (early i hi), t⟩

variable {p : ℕ} [Fact p.Prime]

theorem binom {r j : ℕ} (lt : r+j < p) :
    ((r+j).choose r : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro dv
  apply lt.not_ge
  apply (Fact.out : p.Prime).dvd_factorial.mp
  rw [← Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ r+j)]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _

theorem first {X Y : Finset (ZMod p)} (two : (2:ZMod p) ≠ 0) (pairs : B X = B Y)
    (unit : B X 0 ≠ 0) {r j : ℕ} (lt : r+j < p)
    (hr : Starts (C X + C Y) r) (hj : Starts (C X - C Y) j) :
    Starts (D X - D Y) (r+j) := by
  obtain ⟨before, coeff⟩ := scalar two pairs unit hr hj
  refine ⟨fun i hi => sub_eq_zero.mpr (before _ hi), ?_⟩
  intro h
  have nz := mul_ne_zero (mul_ne_zero hr.2 hj.2) (binom lt)
  apply nz
  rw [Pi.sub_apply] at h
  exact coeff.symm.trans (by rw [h, mul_zero])

assert_kernel_only polarization
assert_kernel_only scalar
assert_kernel_only first

end
end TetraStereo.Four.Midpoint
