import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredClip

/-! # One-sided cost across a batch of newly touched copies -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {K : Type*} {p q r t δ : ℝ} {n d : ℕ} {P Q R A B C : K → ℝ}

def Side (δ p q r a b c : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → deficit a (t^2*b) ≤ penalty p q r t + (2*δ)*c

theorem local_deficit (E : Finset K) (a : ∀ z ∈ E, 0 ≤ A z) (b : ∀ z ∈ E, 0 ≤ B z) :
    deficit (∑ z ∈ E, A z) (∑ z ∈ E, B z) ≤ ∑ z ∈ E, deficit (A z) (B z) := by
  have t := deficit_sum (P := fun z : E => A z) (Q := fun z : E => B z)
    (fun z => a _ z.property) (fun z => b _ z.property)
  simpa only [←attach_eq_univ,sum_attach E (fun z => deficit (A z) (B z)),sum_attach] using t

theorem aggregate_side (E : Finset K) (lo : 0 ≤ δ) (hi : δ ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (le : r ≤ geom p q)
    (sp : ∑ z ∈ E, P z = p) (sq' : ∑ z ∈ E, Q z = q)
    (step : (1-δ)^d * r ≤ ∑ z ∈ E, R z)
    (a : ∀ z ∈ E, 0 ≤ A z) (b : ∀ z ∈ E, 0 ≤ B z)
    (s : ∀ z ∈ E, Side δ (P z) (Q z) (R z) (A z) (B z) (C z)) :
    Side δ p q r (∑ z ∈ E, A z) (∑ z ∈ E, B z) ((d:ℝ)*p+∑ z ∈ E, C z) := by
  intro t ht
  obtain ⟨u,c,l,g,m⟩ := clipped hp hq hr le ht
  have e : u^2*(∑ z ∈ E, B z) ≤ t^2*(∑ z ∈ E, B z) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c l 2) (sum_nonneg b)
  apply (deficit_mono e).trans
  rw [mul_sum]
  refine (local_deficit E a (fun z hz => mul_nonneg (sq_nonneg u) (b z hz))).trans ?_
  apply (sum_le_sum fun z hz => s z hz u c).trans
  unfold penalty at m ⊢
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    ←mul_sum,sp,sq']
  have d0 : 0 ≤ δ*(d:ℝ) := mul_nonneg lo (Nat.cast_nonneg _)
  linarith only [m,mul_le_mul_of_nonneg_left (activation hi hr step) c,
    mul_le_mul_of_nonneg_left g d0]

assert_kernel_only local_deficit
assert_kernel_only aggregate_side

end Stored

end
end TetraStereo.Clar.Hidden
