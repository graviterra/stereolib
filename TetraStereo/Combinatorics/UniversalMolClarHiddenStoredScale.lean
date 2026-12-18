import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredStop

/-! # Homogeneity under independent classical randomization -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {K : Type*} {p q r t δ : ℝ} {n d : ℕ} {P Q R : K → ℝ} {A B : K → Result}
  {x y : Result}

def scale (c : ℝ) (x : Result) : Result := ⟨c*x.accept,c*x.copies⟩

theorem Bounded.scale_event {c : ℝ} (h : Bounded n p x) (hc : 0 ≤ c) :
    Bounded n (c*p) (scale c x) := by
  refine ⟨mul_nonneg hc h.lower,mul_le_mul_of_nonneg_left h.upper hc,mul_nonneg hc h.paid,?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.budget hc

theorem Side.scale_event {a b e c : ℝ} (h : Side δ p q r a b e) (hc : 0 ≤ c) :
    Side δ (c*p) (c*q) (c*r) (c*a) (c*b) (c*e) := by
  intro t ht
  rw [mul_left_comm (t^2),deficit_mul hc]
  have s := mul_le_mul_of_nonneg_left (h t ht) hc
  unfold penalty at s ⊢
  linarith only [s]

theorem Ledger.scale_event {c : ℝ} (h : Ledger δ n p q r x y) (hc : 0 ≤ c) :
    Ledger δ n (c*p) (c*q) (c*r) (scale c x) (scale c y) := by
  have d : agreement (c*p) (c*q) (scale c x) (scale c y) = c * agreement p q x y := by
    simp only [agreement,scale,←mul_sub,scale_geom hc,mul_add]
  refine ⟨h.left.scale_event hc,h.right.scale_event hc,?_,?_,h.first.scale_event hc,?_⟩
  · rw [d,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.cap hc
  · rw [d]
    simp only [scale,scale_geom hc]
    linarith only [mul_le_mul_of_nonneg_left h.both hc]
  simp only [scale,←mul_sub]
  exact h.second.scale_event hc

assert_kernel_only Ledger.scale_event

end Stored

end
end TetraStereo.Clar.Hidden
