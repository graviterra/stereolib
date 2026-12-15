import TetraStereo.Combinatorics.UniversalEnergyAccess
import TetraStereo.Combinatorics.UniversalEnergyComponentCount
import TetraStereo.Combinatorics.UniversalEnergyPathClasses

/-!
# Finite path classes and access for arbitrary algebraic energy sublevels

No restriction on the boundary, compactness, or real parameters.
The path component bound does not depend on the energy threshold.
An accessible limiting geometry need not be permitted at time zero.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open ComponentCount Set Metric

variable {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α]
  (xs : List α) (F : Formula (α ⊕ β)) (D : Formula α) (p : Potential α)
  (full : ∀ i, i ∈ xs)

include full

theorem fibre_locPath (b : β → ℝ) : LocPathConnectedSpace (fibre F b) :=
  locPathConnected_of_finite_balls (fun z _ _ hr => finite_balls xs F full b z hr)

theorem fibre_access (b : β → ℝ) {z : α → ℝ} (hz : z ∈ closure (fibre F b))
    {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ fibre F b ∩ ball z r, ∃ γ : Path z y,
      ∀ t ≠ 0, γ t ∈ fibre F b ∩ ball z r :=
  curve_selection_of_finite_balls (fun _ hs => finite_balls xs F full b z hs) hz hr

theorem level_locPath (a : ℝ) : LocPathConnectedSpace (below D p a) := by
  rw [Param.level_fibre]
  exact fibre_locPath xs _ full _

theorem level_path_count (a : ℝ) :
    Finite (ZerothHomotopy (below D p a)) ∧
    Nat.card (ZerothHomotopy (below D p a)) ≤ componentBound xs D p := by
  rw [Param.level_fibre]
  exact finite_paths xs _ full _

theorem level_access (a : ℝ) {z : α → ℝ} (hz : z ∈ closure (below D p a))
    {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ below D p a ∩ ball z r, ∃ γ : Path z y,
      ∀ t ≠ 0, γ t ∈ below D p a ∩ ball z r := by
  rw [Param.level_fibre] at hz ⊢
  exact fibre_access xs _ full _ hz hr

theorem level_path_iff_component (a : ℝ) {x y : α → ℝ} :
    JoinedIn (below D p a) x y ↔ y ∈ connectedComponentIn (below D p a) x := by
  haveI := level_locPath xs D p full a
  by_cases hx : x ∈ below D p a
  · by_cases hy : y ∈ below D p a
    · exact joinedIn_iff_component hx hy
    exact ⟨fun h => (hy h.target_mem).elim,fun h => (hy (connectedComponentIn_subset _ _ h)).elim⟩
  rw [connectedComponentIn_eq_empty hx]
  exact ⟨fun h => (hx h.source_mem).elim,fun h => h.elim⟩

assert_kernel_only fibre_locPath
assert_kernel_only fibre_access
assert_kernel_only level_locPath
assert_kernel_only level_path_count
assert_kernel_only level_access
assert_kernel_only level_path_iff_component

end TetraStereo.Combinatorics.Universal.Energy
