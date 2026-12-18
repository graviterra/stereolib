import TetraStereo.Combinatorics.FourLawXFour

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

variable (K : Projector x) {u c t : ℝ}

/-- A lower bound on the sum of initial scores, without naming
even one successful target. -/
theorem first (ht : 0 ≤ t) (ha : 0 ≤ 1+t*c)
    (h : c * (capacity x : ℝ) ≤ ∑ b ∈ blocks x, scoreAt x b (K.P b)) :
    (1+t*c)^2 * totalReturn K t 0 ≤ totalReturn K t 1 := by
  let a := 1 + t*c
  have e : totalReturn K t 0 = ∑ b ∈ blocks x, mass x (K.P b) := total_mass K t 0
  have start := initial K t
  have s := sum_le_sum (s := blocks x) fun b _ =>
    first_sq K b t (K.cost b) a
  simp only [rate_eq,sum_add_distrib,← mul_sum,← e] at s
  have nextstep : totalReturn K t 1 =
      ∑ b ∈ blocks x, mass x (advance K b t (K.P b)) := total_mass K t 1
  rw [← nextstep] at s
  have ok : a * totalReturn K t 0 ≤ totalReturn K t 0 +
      t * ∑ b ∈ blocks x, scoreAt x b (K.P b) := by
    rw [start]
    unfold a
    linarith only [mul_le_mul_of_nonneg_left h ht]
  change a^2 * totalReturn K t 0 ≤ _
  linarith only [s,mul_le_mul_of_nonneg_left ok (show 0 ≤ 2*a by
    unfold a; linarith only [ha])]

/-- The one-color sum itself amplifies at least geometrically from
any nonnegative ratio certified at its first step. -/
theorem propagate {a : ℝ} (ha : 0 ≤ a)
    (h : a * totalReturn K t 0 ≤ totalReturn K t 1) (j : ℕ) :
    a^j * (capacity x : ℝ) ≤ totalReturn K t j := by
  have step0 (i : ℕ) : a * totalReturn K t i ≤ totalReturn K t (i+1) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      linarith only [all_convex K t a i,mul_le_mul_of_nonneg_left ih ha]
  induction j with
  | zero => rw [initial,pow_zero,one_mul]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih ha).trans (step0 j)

theorem rank_forecast (ht : 0 ≤ t) (ha : 0 ≤ 1+t*c)
    (h : c * (capacity x : ℝ) ≤
      (capacity x : ℝ) - spread x u * ((blocks x).card - (capacity x : ℝ))) (j : ℕ) :
    ((1+t*c)^2)^j * (capacity x : ℝ) ≤ totalReturn K t j :=
  propagate K (sq_nonneg _) (first K ht ha (h.trans (rank_floor K u))) j

theorem full_rank_return (r : capacity x = (blocks x).card)
    (ht : 0 ≤ t) (j : ℕ) :
    ((1+t)^2)^j * ((blocks x).card : ℝ) ≤ totalReturn K t j := by
  have h := rank_forecast K (u := 0) (c := 1) ht (by linarith)
    (by rw [r]; simp) j
  simpa only [mul_one,r] using h

assert_kernel_only first
assert_kernel_only propagate
assert_kernel_only rank_forecast
assert_kernel_only full_rank_return
#print axioms rank_forecast
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
