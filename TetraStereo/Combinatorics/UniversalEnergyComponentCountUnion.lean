import TetraStereo.Combinatorics.UniversalEnergyLocal

/-!
# Uniform component bounds pass to increasing unions

Selecting finitely many representatives requires only a single stage.
Different components in the union cannot coalesce in that stage.
The argument also bounds path classes if the components of each stage
are path connected.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.ComponentCount
open Set
variable {X : Type} [TopologicalSpace X] {K : Set X} {C : ℕ → Set X} {N : ℕ}

theorem union_classes (inc : Monotone C) (cover : (⋃ n, C n) = K)
    (uniform : ∀ n, Finite (ConnectedComponents (C n)) ∧ Nat.card (ConnectedComponents (C n)) ≤ N)
    {Q : Type} (label : K → Q) (onto : Function.Surjective label)
    (agree : ∀ n (h : C n ⊆ K) (x y : C n), x ∈ connectedComponent y →
      label (inclusion h x) = label (inclusion h y)) :
    Finite Q ∧ Nat.card Q ≤ N := by
  have le (J : Type) [Finite J] (e : J ↪ Q) : Nat.card J ≤ N := by
    choose x hx using fun i => onto (e i)
    have member (i) : ∃ n, (x i).val ∈ C n := mem_iUnion.mp (cover.symm ▸ (x i).property)
    choose k hk using member
    obtain ⟨n,hn⟩ := (finite_range k).bddAbove
    have h : C n ⊆ K := cover ▸ subset_iUnion C n
    let w : J → C n := fun i => ⟨_,inc (hn (mem_range_self i)) (hk i)⟩
    have inj : Function.Injective (fun i => ConnectedComponents.mk (w i)) := by
      intro i j eq
      apply e.injective
      rw [← hx i,← hx j]
      exact agree n h _ _ (ConnectedComponents.coe_eq_coe'.mp eq)
    haveI := (uniform n).1
    exact (Nat.card_le_card_of_injective _ inj).trans (uniform n).2
  haveI fin : Finite Q := by
    by_contra h
    haveI : Infinite Q := ⟨h⟩
    have bad := le (Fin (N+1)) (Fin.valEmbedding.trans (Infinite.natEmbedding _))
    simp at bad
  exact ⟨fin,le _ (Function.Embedding.refl _)⟩

theorem union_bound (inc : Monotone C) (cover : (⋃ n, C n) = K)
    (uniform : ∀ n, Finite (ConnectedComponents (C n)) ∧ Nat.card (ConnectedComponents (C n)) ≤ N) :
    Finite (ConnectedComponents K) ∧ Nat.card (ConnectedComponents K) ≤ N := by
  apply union_classes inc cover uniform ConnectedComponents.mk ConnectedComponents.surjective_coe
  intro n h x y he
  exact ConnectedComponents.coe_eq_coe'.mpr ((continuous_inclusion h).mapsTo_connectedComponent y he)

theorem union_paths (inc : Monotone C) (cover : (⋃ n, C n) = K)
    (uniform : ∀ n, Finite (ConnectedComponents (C n)) ∧ Nat.card (ConnectedComponents (C n)) ≤ N)
    (paths : ∀ n (x y : C n), x ∈ connectedComponent y → Joined x y) :
    Finite (ZerothHomotopy K) ∧ Nat.card (ZerothHomotopy K) ≤ N := by
  apply union_classes inc cover uniform (Quotient.mk (pathSetoid K)) Quotient.mk_surjective
  intro n h x y he
  exact Quotient.sound ((paths n x y he).map (fun p => p.map (continuous_inclusion h)))

assert_kernel_only union_bound
assert_kernel_only union_paths
end TetraStereo.Combinatorics.Universal.Energy.ComponentCount
