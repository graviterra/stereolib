import TetraStereo.Combinatorics.FourLawXForecast

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

variable (K : Projector x) {t : ℝ}

theorem normalize (hb : b ∈ blocks x) (ht : 0 ≤ t) (ok : t * (wt x - 2) ≤ 1)
    (f : Scalar p) :
    mass x (advance K b t f) ≤ (1+t)^2 * mass x f := by
  let g := advance K b t f
  have d : dot x g g = ∑ z ∈ blocks x, weight b t z * f z * g z :=
    paired K b t f (stays K b t f)
  rw [dot_self] at d
  have a : 2 * ∑ z ∈ blocks x, weight b t z * f z * g z ≤
      (1+t)^2 * mass x f + mass x g := by
    rw [mass,mass,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have u : weight b t z ≤ 1+t := by
      have nz : 0 ≤ missing b z := by rw [missing_eq]; positivity
      unfold weight
      nlinarith
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (safe_step hb ht ok z hz) u 2) (sq_nonneg (f z))
    nlinarith only [h,sq_nonneg (weight b t z * f z - g z)]
  change mass x g ≤ _
  linarith only [d,a]

theorem ceiling (ht : 0 ≤ t) (ok : t * (wt x - 2) ≤ 1) (j : ℕ) :
    totalReturn K t j ≤ ((1+t)^2)^j * (capacity x : ℝ) := by
  induction j with
  | zero => rw [initial,pow_zero,one_mul]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
    rw [total_mass,total_mass,mul_sum]
    exact sum_le_sum fun b hb => normalize K hb ht ok _

theorem full_rank_exact (r : capacity x = (blocks x).card)
    (ht : 0 ≤ t) (ok : t * (wt x - 2) ≤ 1) (j : ℕ) :
    totalReturn K t j = ((1+t)^2)^j * ((blocks x).card : ℝ) :=
  le_antisymm (by rw [← r];exact ceiling K ht ok j) (full_rank_return K r ht j)

theorem turn_by_rank (L : Projector (flip x)) {j : ℕ} {u c : ℝ}
    (ha : 0 ≤ 1+speed p*c)
    (h : c * (capacity x : ℝ) ≤
      (capacity x : ℝ) - spread x u * ((blocks x).card - (capacity x : ℝ)))
    (cross : (capacity x : ℝ) + capacity (flip x) <
      ((1+speed p*c)^2)^j * (capacity x : ℝ)) :
    ∃ i < j, ∀ k ≥ i, joint K L k < joint K L (k+1) := by
  apply permanent K L
  rw [joint_start]
  exact (cross.trans_le (rank_forecast K (speed_pos _).le ha h j)).trans_le
    (le_add_of_nonneg_right (total_nonnegative L _ j))

assert_kernel_only normalize
assert_kernel_only ceiling
assert_kernel_only full_rank_exact
assert_kernel_only turn_by_rank
#print axioms full_rank_exact
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
