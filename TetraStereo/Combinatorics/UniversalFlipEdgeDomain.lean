import TetraStereo.Combinatorics.UniversalFlipPolygon
import TetraStereo.Combinatorics.UniversalFlipPivotBase

/-!
# Convex conditions on the squared cyclic edge lengths

A single vector of squared lengths is read in cyclic order. The
conditions may couple different entries.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip Set
variable {n : ℕ} {p q : Fin (n+3) → V}

noncomputable def edges (p : Fin (n+3) → V) (i : Fin (n+3)) : ℝ := ‖p i - p (i+1)‖^2

theorem edges_eq (h : sameEdges p q) : edges q = edges p :=
  funext fun i => congrArg (fun a : ℝ => a^2) (h i)

theorem along_edges {D : Set (Fin (n+3) → ℝ)} (conv : Convex ℝ D) :
    Along (cycle n) {z | edges z ∈ D} := by
  intro x hx y hy t z hz
  have eq : edges z = (1-(t:ℝ)) • edges x + (t:ℝ) • edges y := by
    funext i
    obtain ⟨e,he,j,k,a,b⟩ := cycle_edges n i
    have d := congrFun (congrFun (hz e he) j) k
    simp only [dist,blend,a,b] at d
    exact d
  change edges z ∈ D
  rw [eq]
  exact conv hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem polygon_edges (l h : Fin (n+3) → ℝ) :
    polygon l h = {z | edges z ∈ Icc l h} := by
  ext z
  exact ⟨fun hz => ⟨fun i => (hz i).1,fun i => (hz i).2⟩,
    fun hz i => ⟨hz.1 i,hz.2 i⟩⟩

theorem edges_positive {l h : Fin (n+3) → ℝ} (hl : ∀ i, 0 < l i)
    (hp : p ∈ polygon l h) (i) : p i ≠ p (i+1) := by
  intro eq
  have pos := (hl i).trans_le (hp i).1
  simp [eq] at pos

assert_kernel_only along_edges
assert_kernel_only polygon_edges
assert_kernel_only edges_positive

end TetraStereo.Combinatorics.Universal.Flip.Cone
