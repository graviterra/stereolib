import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredCombine

/-! # Early stopping with arbitrary acceptance probability -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {K : Type*} {p q r t δ : ℝ} {n d : ℕ} {P Q R : K → ℝ} {A B : K → Result}
  {x y : Result}

theorem stop_side {a : ℝ} (l : 0 ≤ a) (u : a ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (le : r ≤ geom p q) : Side δ p q r (a*p) (a*q) 0 := by
  intro t ht
  rw [mul_left_comm (t^2),deficit_mul l,mul_zero,add_zero]
  exact (mul_le_of_le_one_left (deficit_ge _ _) u).trans (penalty_nonnegative hp hq le ht)

theorem stop_valid {a : ℝ} (l : 0 ≤ a) (u : a ≤ 1) (hp : 0 ≤ p) :
    Bounded n p ⟨a*p,0⟩ :=
  ⟨mul_nonneg l hp,mul_le_of_le_one_left hp u,le_rfl,mul_nonneg (Nat.cast_nonneg _) hp⟩

theorem stop_ledger {a : ℝ} (l : 0 ≤ a) (u : a ≤ 1)
    (lo : 0 ≤ δ) (hi : δ ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (le : r ≤ geom p q) : Ledger δ n p q r ⟨a*p,0⟩ ⟨a*q,0⟩ := by
  have d (z : ℝ) : z - a*z = (1-a)*z := by ring
  have k : agreement p q ⟨a*p,0⟩ ⟨a*q,0⟩ = geom p q := by
    simp only [agreement,d,scale_geom l,scale_geom (sub_nonneg.mpr u)]
    ring
  refine ⟨stop_valid l u hp,stop_valid l u hq,?_,?_,stop_side l u hp hq le,?_⟩
  · rw [k]
    exact (mul_le_of_le_one_left hr
      (pow_le_one₀ (sub_nonneg.mpr hi) (sub_le_self 1 lo))).trans le
  · rw [k]
    exact le_add_of_le_of_nonneg le (mul_nonneg lo (geom_ge _ _))
  simp only [d]
  exact stop_side (sub_nonneg.mpr u) (sub_le_self _ l) hq hp (le.trans_eq (reverse_geom _ _))

assert_kernel_only stop_ledger

end Stored

end
end TetraStereo.Clar.Hidden
