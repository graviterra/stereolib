import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteCases

/-! # A pointwise three-round obstruction for planar or orthogonal palettes -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Flat.rotate (g : Flat u) : Flat (u ∘ move) :=
  fun i j k => g (move i) (move j) (move k)

theorem Vanish.canonical (e : Vanish A B u) (g : Flat u) (t : Batch.canonical A) : False := by
  have k := e.two g
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by decide : (∅ : Mask).card ≠ 2) k
  · exact (by decide : ({s₀} : Mask).card ≠ 2) k
  · obtain ⟨_,v⟩ := align e g (by decide)
    exact v.impossible1
  · obtain ⟨_,v⟩ := align e g (by decide)
    exact v.impossible2
  · obtain ⟨_,v⟩ := align e g (by decide)
    exact v.impossible3
  · exact (by decide : ({s₀,s₁,s₂} : Mask).card ≠ 2) k
  · exact (by decide : ({s₀,s₁,s₃} : Mask).card ≠ 2) k
  · exact (by decide : ({s₀,s₁,s₄} : Mask).card ≠ 2) k
  exact (by decide : ({s₀,s₂,s₄} : Mask).card ≠ 2) k

theorem Vanish.no_flat (e : Vanish A B u) (g : Flat u) : False := by
  rcases cyclic_cases A ((e.two g).le.trans (by decide)) with h|h|h|h|h|h
  · exact e.canonical g h
  · exact e.shifted.canonical g.rotate h
  · exact e.shifted.shifted.canonical g.rotate.rotate h
  · exact e.shifted.shifted.shifted.canonical g.rotate.rotate.rotate h
  · exact e.shifted.shifted.shifted.shifted.canonical g.rotate.rotate.rotate.rotate h
  exact e.shifted.shifted.shifted.shifted.shifted.canonical g.rotate.rotate.rotate.rotate.rotate h

theorem obstruction (g : Narrow u) (e : Vanish A B u) : False :=
  g.elim e.no_flat e.no_grid

assert_kernel_only Vanish.no_flat
assert_kernel_only Vanish.no_grid
assert_kernel_only obstruction

end
end TetraStereo.Clar.Affinity.Route
