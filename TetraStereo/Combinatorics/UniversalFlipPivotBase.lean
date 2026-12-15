import TetraStereo.Combinatorics.UniversalShapeRotation

/-!
# Edge-preserving motions of a labelled cycle
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip

variable {n : ℕ} {p q r : Fin (n+3) → V}

/-- Each cyclic edge retains its original length. No non-edge
separation is imposed. -/
def sameEdges (p q : Fin (n+3) → V) : Prop :=
  ∀ i, ‖q i - q (i+1)‖ = ‖p i - p (i+1)‖

theorem sameEdges.refl (p : Fin (n+3) → V) : sameEdges p p := fun _ => rfl

theorem sameEdges.symm (h : sameEdges p q) : sameEdges q p := fun i => (h i).symm

theorem sameEdges.trans (h : sameEdges p q) (g : sameEdges q r) : sameEdges p r :=
  fun i => (g i).trans (h i)

theorem sameEdges.ne (h : sameEdges p q) (ne : ∀ i, p i ≠ p (i+1)) (i : Fin (n+3)) :
    q i ≠ q (i+1) := by
  intro eq
  have e := (h i).symm
  rw [eq,sub_self,norm_zero] at e
  exact ne i (sub_eq_zero.mp (norm_eq_zero.mp e))

assert_kernel_only sameEdges.trans
assert_kernel_only sameEdges.ne

end TetraStereo.Combinatorics.Universal.Flip.Cone
