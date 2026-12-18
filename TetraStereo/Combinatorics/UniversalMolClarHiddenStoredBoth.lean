import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredOne

/-! # Combining the two hypotheses without losing the geometric-mean bound -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {K : Type*} {p q r t δ : ℝ} {n d : ℕ} {P Q R A B C : K → ℝ}

theorem scale_geom {c : ℝ} (h : 0 ≤ c) (a b : ℝ) : geom (c*a) (c*b) = c * geom a b := by
  rw [geom,geom,Real.sqrt_mul h,Real.sqrt_mul h,mul_mul_mul_comm,Real.mul_self_sqrt h]

theorem join_geom {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    geom a b + geom c e ≤ geom (a+c) (b+e) := by
  have g := sum_geom univ (P := fun x : Bool => if x then a else c)
    (Q := fun x => if x then b else e)
    (fun _ _ => by dsimp only; split <;> assumption) (fun _ _ => by dsimp only; split <;> assumption)
  simpa only [Fintype.sum_bool,Bool.false_eq_true,if_true,if_false] using g

theorem aggregate_both (E : Finset K) {s : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1)
    (hr : 0 ≤ r) (le : r ≤ geom p q)
    (step : (1-δ)^d * r ≤ ∑ z ∈ E, R z)
    (a : ∀ z ∈ E, 0 ≤ A z) (b : ∀ z ∈ E, 0 ≤ B z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (total : (∑ z ∈ E, C z) ≤ s)
    (h : ∀ z ∈ E, R z ≤ C z + δ * geom (A z) (B z)) :
    r ≤ s + δ * geom ((d:ℝ)*p+∑ z ∈ E, A z) ((d:ℝ)*q+∑ z ∈ E, B z) := by
  have x := sum_le_sum h
  rw [sum_add_distrib,←mul_sum] at x
  have y := join_geom (mul_nonneg (Nat.cast_nonneg d) hp) (mul_nonneg (Nat.cast_nonneg d) hq)
    (sum_nonneg a) (sum_nonneg b)
  rw [scale_geom (Nat.cast_nonneg _)] at y
  linarith only [x,total,activation hi hr step,mul_le_mul_of_nonneg_left y lo,
    mul_le_mul_of_nonneg_left (sum_geom E a b) lo,
    mul_le_mul_of_nonneg_left le (mul_nonneg lo (Nat.cast_nonneg d))]

theorem aggregate_cap (E : Finset K) {s : ℝ} (hi : δ ≤ 1)
    (step : (1-δ)^d * r ≤ ∑ z ∈ E, R z) (total : (∑ z ∈ E, C z) ≤ s)
    (h : ∀ z ∈ E, (1-δ)^n * R z ≤ C z) :
    (1-δ)^(d+n) * r ≤ s := by
  rw [add_comm d n,pow_add,mul_assoc]
  apply (mul_le_mul_of_nonneg_left step (pow_nonneg (sub_nonneg.mpr hi) n)).trans
  rw [mul_sum]
  exact (sum_le_sum h).trans total

assert_kernel_only aggregate_both
assert_kernel_only aggregate_cap

end Stored

end
end TetraStereo.Clar.Hidden
