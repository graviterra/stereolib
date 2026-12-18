import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackInterior

/-! # Binary comparison on any finite set of labels with a likelihood gap -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {r : Bool} {x y : ℝ}

namespace Feedback

theorem channel {K : Type*} (E : Finset K) (M : Bool → K → ℝ)
    (nn : ∀ b z, z ∈ E → 0 ≤ M b z)
    (gap : ∀ z ∈ E, M false z ≤ 3/5*M true z ∨ peak r*M true z ≤ M false z)
    (tot : ∀ b, ∑ z ∈ E, M b z = if b then y else x) :
    ∃ F : K → Bool → ℝ, (∀ z, Distribution (F z)) ∧
      ∀ b c, cut r x y b c = ∑ z ∈ E, M b z * F z c := by
  by_cases e : x ≤ 3/5*y ∨ peak r*y ≤ x
  · exact ⟨fun _ => atom (tag x y),fun _ => atom_dist _,fun b c => by
      rw [←sum_mul,tot,cut,if_pos e]⟩
  push_neg at e
  let p (z : K) := M false z ≤ 3/5*M true z
  let L := E.filter p
  let H := E.filter fun z => ¬p z
  let A (b : Bool) := ∑ z ∈ L, M b z
  let B (b : Bool) := ∑ z ∈ H, M b z
  have a (b : Bool) : 0 ≤ A b := sum_nonneg fun z hz => nn b z (mem_filter.mp hz).1
  have t : 0 ≤ B true := sum_nonneg fun z hz => nn true z (mem_filter.mp hz).1
  have total (b : Bool) : A b + B b = if b then y else x :=
    (sum_filter_add_sum_filter_not E p (M b)).trans (tot b)
  have lo : A false ≤ 3/5*A true := by
    unfold A
    rw [mul_sum]
    exact sum_le_sum fun z hz => (mem_filter.mp hz).2
  have hi : peak r*B true ≤ B false := by
    unfold B
    rw [mul_sum]
    exact sum_le_sum fun z hz => (gap z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2
  obtain ⟨f,g,u,v,l⟩ := interior lo hi (total false) (total true) e.1 e.2 (a _) (a _) t
  refine ⟨fun z => if p z then f else g,fun z => by dsimp only; split <;> assumption,fun b c => ?_⟩
  have m : cut r x y b c = A b * f c + B b * g c := by cases b <;> exact l _ _
  dsimp only
  rw [m,←sum_filter_add_sum_filter_not E p]
  unfold A B L H
  rw [sum_mul,sum_mul]
  congr 1
  · exact sum_congr rfl fun _ hz => by rw [if_pos (mem_filter.mp hz).2]
  exact sum_congr rfl fun _ hz => by rw [if_neg (mem_filter.mp hz).2]

assert_kernel_only channel

end Feedback

end
end TetraStereo.Clar.Hidden
