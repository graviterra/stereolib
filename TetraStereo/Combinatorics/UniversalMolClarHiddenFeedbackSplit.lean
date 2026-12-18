import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackChannel

/-! # Stochastic splitting of a partial cut into a sum of child cuts -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {r : Bool} {x y : ℝ}

namespace Feedback

/-- Expose a child label and use its own cut. This experiment dominates the parent
cut for all finite decompositions, including children of zero probability. -/
theorem splitting (r : Bool) {K : Type*} (E : Finset K) (X Y : K → ℝ)
    (hx : ∀ z ∈ E, 0 ≤ X z) (hy : ∀ z ∈ E, 0 ≤ Y z)
    (sx : ∑ z ∈ E, X z = x) (sy : ∑ z ∈ E, Y z = y) :
    ∃ F : K → Bool → Bool → ℝ, (∀ z d, Distribution (F z d)) ∧
      ∀ b c, cut r x y b c = ∑ z ∈ E, ∑ d, cut r (X z) (Y z) b d * F z d c := by
  let M (b : Bool) (z : K × Bool) := cut r (X z.1) (Y z.1) b z.2
  have tot (b : Bool) : ∑ z ∈ E ×ˢ (univ : Finset Bool), M b z = if b then y else x := by
    rw [sum_product]
    simp only [M,cut_total]
    cases b
    · exact sx
    exact sy
  obtain ⟨G,g,e⟩ := channel (r := r) _ M (fun _ _ hz =>
    cut_nonneg _ _ _ (hx _ (mem_product.mp hz).1) (hy _ (mem_product.mp hz).1))
    (fun _ _ => cut_gap _ _ _ _) tot
  refine ⟨fun z d => G (z,d),fun _ _ => g _,fun b c => ?_⟩
  rw [e,sum_product]

assert_kernel_only splitting

end Feedback

end
end TetraStereo.Clar.Hidden
