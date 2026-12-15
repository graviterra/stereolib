import TetraStereo.Combinatorics.UniversalEnergyReal
import TetraStereo.Combinatorics.UniversalEnergyComponentCountStages
import TetraStereo.Combinatorics.UniversalEnergyComponentCountUnion

/-!
# A parameter-independent bound on components of every real fibre

Compact stages share a single formula, so the same degree sum controls
every stage. An arbitrary finite choice of distinct components has
representatives together in some stage. Consequently the bound applies
also to the entire fibre, including unbounded or non-locally-closed sets.
The specialization to energy sublevels uses a free real threshold.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set

variable {α β : Type} [DecidableEq α] [DecidableEq β] (xs : List α)

namespace ComponentCount

variable (F : Formula (α ⊕ β))

def fibreBoundAll := fibreBound xs (stageF xs F)

theorem fibreBoundAll_spec [Fintype α] (full : ∀ i, i ∈ xs) (b : β → ℝ) :
    Finite (ConnectedComponents (fibre F b)) ∧
      Nat.card (ConnectedComponents (fibre F b)) ≤ fibreBoundAll xs F :=
  union_bound (stage_mono xs F b) (stage_cover xs F b) fun n =>
    fibreBound_spec xs (stageF xs F) full _ (stage_compact xs F b full n)

assert_kernel_only fibreBoundAll_spec

end ComponentCount

open ComponentCount

variable (D : Formula α) (p : Potential α)

def levelFamily : Formula (α ⊕ Unit) := Param.member D p Sum.inl (.inr ())

/-- The input contains no value for the energy threshold. -/
def componentBound := fibreBoundAll xs (levelFamily D p)

theorem componentBound_spec [Fintype α] (a : ℝ) (full : ∀ i, i ∈ xs) :
    Finite (ConnectedComponents (below D p a)) ∧
      Nat.card (ConnectedComponents (below D p a)) ≤ componentBound xs D p := by
  rw [Param.level_fibre]
  exact fibreBoundAll_spec xs _ full _

/-- A more direct degree sum when the given sublevel is compact. -/
theorem compact_componentBound_spec [Fintype α] (a : ℝ) (full : ∀ i, i ∈ xs)
    (hc : IsCompact (below D p a)) :
    Finite (ConnectedComponents (below D p a)) ∧
      Nat.card (ConnectedComponents (below D p a)) ≤ fibreBound xs (levelFamily D p) := by
  rw [Param.level_fibre] at hc ⊢
  exact fibreBound_spec xs _ full _ hc

assert_kernel_only componentBound_spec
assert_kernel_only compact_componentBound_spec

end TetraStereo.Combinatorics.Universal.Energy
