import TetraStereo.Combinatorics.FourLawXCeiling

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

variable (K : Projector x) {t a : ℝ}

/-- The tangent inequality for the powers follows by telescoping
the squared residual of the return recurrence. -/
theorem tangent (t : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    (i:ℝ) * totalReturn K t (i+1) - (i+1:ℝ)*a*totalReturn K t i ≥
    -(a^(i+1)) * (capacity x : ℝ) := by
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    rw [Nat.cast_succ,pow_succ _ (i+1)]
    have u := mul_le_mul_of_nonneg_left ih ha
    have v := mul_le_mul_of_nonneg_left (all_convex K t a i)
      (show (0:ℝ) ≤ (i:ℝ)+1 by positivity)
    linarith only [u,v]

/-- The steepest possible loss of a return at time j is bounded by
a function of j times its starting rank. -/
theorem braking (t : ℝ) (j : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (e : (j+1:ℝ)*a = (j:ℝ)) :
    (j:ℝ) * (totalReturn K t j - totalReturn K t (j+1)) ≤
    a^(j+1) * (capacity x : ℝ) := by
  have h := tangent K t ha j
  rw [e] at h
  linarith only [h]

theorem turn (L : Projector (flip x))
    (r : capacity x = (blocks x).card) (j : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (e : (j+1:ℝ)*a = (j:ℝ))
    (cross : a^(j+1) * (capacity (flip x) : ℝ) <
      (j:ℝ) * (((1+speed p)^2)^j * ((1+speed p)^2 - 1) * (capacity x : ℝ))) :
    ∀ i ≥ j, joint K L i < joint K L (i+1) := by
  apply rising_forever K L
  unfold joint
  rw [full_rank_exact K r (speed_pos _).le (speed_ok _) j,
      full_rank_exact K r (speed_pos _).le (speed_ok _) (j+1),← r,pow_succ ((1+speed p)^2) j]
  have h := (braking L (speed p) j ha e).trans_lt cross
  by_contra! no
  linarith only [h,mul_le_mul_of_nonneg_left no (Nat.cast_nonneg (α := ℝ) j)]

/-- The numerical implication uses only the specified ranks.
The rank calculation for a concrete ring is separate. -/
theorem turn29 (v : Word 29) (K : Projector v) (L : Projector (flip v))
    (r : capacity v = 224) (n : (blocks v).card = 224) (s : capacity (flip v) = 378) :
    ∀ i ≥ 6, joint K L i < joint K L (i+1) := by
  haveI : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact turn K L (r.trans n.symm) 6 (by norm_num : (0:ℝ) ≤ 6/7)
    (by norm_num) (by rw [r,s];norm_num [speed])

assert_kernel_only tangent
assert_kernel_only braking
assert_kernel_only turn
assert_kernel_only turn29
#print axioms turn29
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
