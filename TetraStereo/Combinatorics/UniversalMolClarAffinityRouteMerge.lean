import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteChain

/-! # Collapsing the first two levels when at most one overlap is possible -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

def OneOverlap (u : Rays) (A : Mask) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ k, inner (u i) (u k) * inner (u j) (u k) = 0

theorem Vanish.additional (e : Vanish A B u) (d : OneOverlap u A)
    (a : i ∈ A) (b : j ∈ B) (p : i ≠ j) : inner (u i) (u j) = 0 := by
  by_contra t
  have c := e.first.mono (erase_subset i A)
  have k : probe u (A.erase i ∪ {i,j}) = probe u {i,j} := by
    apply c.clear
    intro x h y r
    obtain ⟨v,w⟩ := mem_erase.mp h
    rcases mem_insert.mp r with r|r
    · subst y; exact e.first _ w _ a v
    have g := d i a x w v.symm j
    rw [mem_singleton.mp r]
    exact (mul_eq_zero.mp g).resolve_left t
  apply t (detect p _)
  rw [←k]
  rw [union_insert,←insert_union,insert_erase a]
  exact e.zero _ (.inr (.inl ⟨subset_union_left,union_subset e.grow
    (singleton_subset_iff.mpr b)⟩))

theorem Vanish.merge (e : Vanish A B u) (d : OneOverlap u A) : Separated u B := by
  intro i a j b p
  by_cases iA : i ∈ A
  · exact e.additional d iA b p
  by_cases jA : j ∈ A
  · exact (Batch.symm _ _).trans (e.additional d jA a p.symm)
  have k : probe u (A ∪ {i,j}) = probe u {i,j} := by
    apply e.first.clear
    intro x h y r
    rcases mem_insert.mp r with r|r
    · subst y
      exact e.additional d h a (by rintro rfl; exact iA h)
    rw [mem_singleton.mp r]
    exact e.additional d h b (by rintro rfl; exact jA h)
  apply detect p
  rw [←k]
  exact e.zero _ (.inr (.inl ⟨subset_union_left,union_subset e.grow
    (insert_subset_iff.mpr ⟨a,singleton_subset_iff.mpr b⟩)⟩))

theorem Vanish.no_merge (e : Vanish A B u) (d : OneOverlap u A) : False := by
  apply no_equal B u
  refine ⟨e.unit,fun T t => ?_⟩
  rcases t with a|a
  · exact ((e.merge d).mono a).zero
  exact e.zero _ (.inr (.inr a))

theorem Vanish.no_grid (e : Vanish A B u) (g : Grid u) : False := by
  apply e.no_merge
  intro i a j b p k
  simpa only [e.first i a j b p,zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul] using g i j k

assert_kernel_only Vanish.no_merge
assert_kernel_only Vanish.no_grid

end
end TetraStereo.Clar.Affinity.Route
