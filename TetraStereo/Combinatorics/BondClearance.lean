import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Clearance along two straight bonds

Coordinates may vary independently subject to the stated length and
endpoint inequalities. No assumption on the relative directions of the
segments is required. The radial tests use squared radii and an axial
separation in one common coordinate system.
-/

namespace TetraStereo.Combinatorics.BondClearance

noncomputable section

variable {I : Type*} [Fintype I]

/-- Squared Euclidean distance on a finite tuple of real coordinates. -/
def distSq (a b : I → ℝ) : ℝ := ∑ i, (a i - b i) ^ 2

/-- The point at parameter `t`, from `a` at zero to `b` at one. -/
def along (a b : I → ℝ) (t : ℝ) (i : I) : ℝ := (1 - t) * a i + t * b i

/-- Exact variance identity. The endpoint average overcounts by one
correction for each segment. This equality also holds on the extended lines. -/
theorem interpolation (a b c d : I → ℝ) (t u : ℝ) :
    distSq (along a b t) (along c d u) =
      (1 - t) * ((1 - u) * distSq a c + u * distSq a d) +
      t * ((1 - u) * distSq b c + u * distSq b d) -
      t * (1 - t) * distSq a b - u * (1 - u) * distSq c d := by
  unfold distSq along
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mix_lower {x y m t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (hx : m ≤ x) (hy : m ≤ y) : m ≤ (1 - t) * x + t * y := by
  calc
    _ = (1 - t) * m + t * m := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left hy lo)

private theorem correction (a b : I → ℝ) (t : ℝ) :
    t * (1 - t) * distSq a b ≤ distSq a b / 4 := by
  have pos : 0 ≤ distSq a b := Finset.sum_nonneg fun i _ => sq_nonneg _
  have quarter : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  linarith only [mul_le_mul_of_nonneg_right quarter pos]

/-- A common lower bound on the four cross distances squared costs at most
one quarter of the sum of the squared lengths when extended to the segments. -/
theorem segment_lower {a b c d : I → ℝ} {t u m : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ac : m ≤ distSq a c) (ad : m ≤ distSq a d)
    (bc : m ≤ distSq b c) (bd : m ≤ distSq b d) :
    m - (distSq a b + distSq c d) / 4 ≤ distSq (along a b t) (along c d u) := by
  rw [interpolation]
  have avg := mix_lower ht ht' (mix_lower hu hu' ac ad) (mix_lower hu hu' bc bd)
  linarith only [avg, correction a b t, correction c d u]

/-- Squared lengths three and squared cross distances at least three give
a squared clearance of at least three halves everywhere on the two bonds. -/
theorem segment_clearance {a b c d : I → ℝ} {t u : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ab : distSq a b = 3) (cd : distSq c d = 3)
    (ac : 3 ≤ distSq a c) (ad : 3 ≤ distSq a d)
    (bc : 3 ≤ distSq b c) (bd : 3 ≤ distSq b d) :
    3 / 2 ≤ distSq (along a b t) (along c d u) := by
  have h := segment_lower ht ht' hu hu' ac ad bc bd
  rw [ab, cd] at h
  linarith only [h]

/-- An exact test without square roots for a lower bound on axial plus
radial separation. The sign constraint excludes the unwanted square root. -/
theorem radial_iff {d P Q m : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    m ≤ d ^ 2 + (Real.sqrt P - Real.sqrt Q) ^ 2 ↔
      0 ≤ d ^ 2 + P + Q - m ∧ 4 * P * Q ≤ (d ^ 2 + P + Q - m) ^ 2 := by
  have nonneg : 0 ≤ 2 * (Real.sqrt P * Real.sqrt Q) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg Q))
  have square : (2 * (Real.sqrt P * Real.sqrt Q)) ^ 2 = 4 * P * Q := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hQ]
    ring
  have expand : d ^ 2 + (Real.sqrt P - Real.sqrt Q) ^ 2 =
      d ^ 2 + P + Q - 2 * (Real.sqrt P * Real.sqrt Q) := by
    rw [sub_sq, Real.sq_sqrt hP, Real.sq_sqrt hQ]
    ring
  rw [expand]
  constructor
  · intro bound
    have le : 2 * (Real.sqrt P * Real.sqrt Q) ≤ d ^ 2 + P + Q - m := by linarith
    refine ⟨nonneg.trans le, ?_⟩
    rw [← square]
    exact pow_le_pow_left₀ nonneg le 2
  · rintro ⟨sign, bound⟩
    rw [← square] at bound
    linarith only [le_of_sq_le_sq bound sign]

/-- The same polynomial test protects every relative angle of two planar
radius vectors. Their squared radii suffice, with no choice of rotation. -/
theorem independent_rotations {d x y z w P Q : ℝ}
    (first : x ^ 2 + y ^ 2 = P) (second : z ^ 2 + w ^ 2 = Q)
    (sign : 0 ≤ d ^ 2 + P + Q - 18)
    (bound : 4 * P * Q ≤ (d ^ 2 + P + Q - 18) ^ 2) :
    18 ≤ d ^ 2 + (x - z) ^ 2 + (y - w) ^ 2 := by
  have dot : 2 * (x * z + y * w) ≤ d ^ 2 + P + Q - 18 := by
    refine le_of_sq_le_sq (le_trans ?_ bound) sign
    rw [← first, ← second]
    nlinarith only [sq_nonneg (x * w - y * z)]
  linarith only [dot, first, second]

end

end TetraStereo.Combinatorics.BondClearance

assert_kernel_only TetraStereo.Combinatorics.BondClearance.interpolation
assert_kernel_only TetraStereo.Combinatorics.BondClearance.segment_lower
assert_kernel_only TetraStereo.Combinatorics.BondClearance.segment_clearance
assert_kernel_only TetraStereo.Combinatorics.BondClearance.radial_iff
assert_kernel_only TetraStereo.Combinatorics.BondClearance.independent_rotations
