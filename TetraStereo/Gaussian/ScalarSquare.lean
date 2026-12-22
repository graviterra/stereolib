import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Graviterra — exchanging two operators by a square of rational tests

A countable family of one-coordinate budgets excludes only countably many
scalars. At any remaining scalar, two uses of the specialization estimate
in opposite orders give exactly equal ranks for every joint test.
The indices in ℕ select distinct rational specializations.
-/

noncomputable section
namespace Graviterra.ScalarSquare

open Finset

/-- Specialization errors across an arbitrary family of candidate scalars. -/
theorem exceptional {E I : Type*} [Countable I] (r : I → E → ℝ) (g h : I → ℝ)
    (budget : ∀ i, ∀ F : Finset E, ∑ c ∈ F, |r i c - g i| ≤ h i) :
    {c | ∃ i, r i c ≠ g i}.Countable := by
  let d (i : I) (c : E) := |r i c - g i|
  have hc (i : I) : (Function.support (d i)).Countable :=
    (summable_of_sum_le (fun c => abs_nonneg (r i c - g i)) (budget i)).countable_support
  apply (Set.countable_iUnion hc).mono
  rintro c ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, abs_ne_zero.mpr (sub_ne_zero.mpr hi)⟩

/-- Mean-free form of the comparison with a square of n² evaluations. -/
theorem square_bound (v h k : ℝ) (x : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (n : ℕ)
    (outer : ∑ i ∈ range n, |x i - v| ≤ h)
    (inner : ∀ i, ∑ j ∈ range n, |R i j - x i| ≤ k) :
    |(∑ i ∈ range n, ∑ j ∈ range n, R i j) - n * ((n : ℝ) * v)| ≤
      (n : ℝ) * (h + k) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ho := (abs_sum_le_sum_abs (fun i => x i - v) (range n)).trans outer
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at ho
  have hi : ∑ i ∈ range n, |(∑ j ∈ range n, R i j) - n * x i| ≤ (n : ℝ) * k := by
    have hb := sum_le_sum (s := range n) (fun i _ =>
      (abs_sum_le_sum_abs (fun j => R i j - x i) (range n)).trans (inner i))
    simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using hb
  have h₁ := (abs_sum_le_sum_abs
    (fun i => (∑ j ∈ range n, R i j) - n * x i) (range n)).trans hi
  rw [sum_sub_distrib, ← mul_sum] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ho hn
  rw [← abs_of_nonneg hn, ← abs_mul, mul_sub, abs_of_nonneg hn] at h₂
  rw [mul_add, add_comm ((n : ℝ) * h)]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- For a test R(s,t), a and b are its ranks at (U,C) and (C,U),
x and y give its ranks at (qᵢ,C) and (C,qⱼ), respectively. -/
theorem exchange (a b h k : ℝ) (x y : ℕ → ℝ) (R : ℕ → ℕ → ℝ)
    (left : ∀ n, ∑ i ∈ range n, |x i - a| ≤ h)
    (right : ∀ n, ∑ j ∈ range n, |y j - b| ≤ k)
    (row : ∀ i n, ∑ j ∈ range n, |R i j - x i| ≤ k)
    (col : ∀ j n, ∑ i ∈ range n, |R i j - y j| ≤ h) :
    a = b := by
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_gt ((h + k + (k + h)) / |a - b|)
  let n := m + 1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hm' : (m : ℝ) < n := Nat.cast_lt.mpr (Nat.lt_succ_self _)
  have ha := square_bound a h k x R n (left n) (fun i => row i n)
  have hb := square_bound b k h y (fun j i => R i j) n (right n) (fun j => col j n)
  rw [sum_comm] at hb
  rw [abs_sub_comm] at ha
  have htot := (abs_sub_le _ _ _).trans (add_le_add ha hb)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hn, ← mul_add] at htot
  exact not_lt_of_ge (le_of_mul_le_mul_left htot hn) ((div_lt_iff₀ hp).mp (hm.trans hm'))

/-- The hypotheses are the single-variable bounds at U with ordinary scalar
parameters, and the one-variable budgets over all candidates at rational
specializations of the other coordinate. There is no joint equality assumed. -/
theorem cocountable_exchange {E I : Type*} [Countable I]
    (a b : I → E → ℝ) (h k : I → ℝ) (R : I → ℕ → ℕ → ℝ)
    (x y : I → ℕ → E → ℝ) (u v : I → ℕ → ℝ)
    (left : ∀ i c n, ∑ j ∈ range n, |x i j c - a i c| ≤ h i)
    (right : ∀ i c n, ∑ j ∈ range n, |y i j c - b i c| ≤ k i)
    (rows : ∀ i j n, ∑ l ∈ range n, |R i j l - u i j| ≤ k i)
    (cols : ∀ i j n, ∑ l ∈ range n, |R i l j - v i j| ≤ h i)
    (row_candidates : ∀ i j, ∀ F : Finset E, ∑ c ∈ F, |x i j c - u i j| ≤ k i)
    (col_candidates : ∀ i j, ∀ F : Finset E, ∑ c ∈ F, |y i j c - v i j| ≤ h i) :
    {c | ∃ i, a i c ≠ b i c}.Countable := by
  have hr := exceptional (fun p : I × ℕ => x p.1 p.2) (fun p => u p.1 p.2)
    (fun p => k p.1) (fun p => row_candidates p.1 p.2)
  have hc := exceptional (fun p : I × ℕ => y p.1 p.2) (fun p => v p.1 p.2)
    (fun p => h p.1) (fun p => col_candidates p.1 p.2)
  apply (hr.union hc).mono
  rintro c ⟨i, hi⟩
  by_contra hbad
  apply hi
  apply exchange _ _ (h i) (k i) (fun j => x i j c) (fun j => y i j c)
    (R i) (left i c) (right i c)
  · intro j n
    have he : x i j c = u i j := by
      by_contra hf
      exact hbad (Or.inl ⟨(i, j), hf⟩)
    rw [he]
    exact rows i j n
  · intro j n
    have he : y i j c = v i j := by
      by_contra hf
      exact hbad (Or.inr ⟨(i, j), hf⟩)
    rw [he]
    exact cols i j n

#print axioms exceptional
#print axioms square_bound
#print axioms exchange
#print axioms cocountable_exchange

end Graviterra.ScalarSquare
end
