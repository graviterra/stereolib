import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteParseval
import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchRecord

/-! # Pulling a global adaptive trajectory back to each tile -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {h : Fin n → List Mask}

def Layout.partOf (A : Sites I → Bool) (i : Fin n) :=
  univ.filter fun t => (l.groups A).1 i t = true

omit [Fintype I] [Fintype J] in
theorem Layout.part_labels (A : Sites I → Bool) (i : Fin n) :
    labels (l.partOf A i) = (l.groups A).1 i := by
  funext t; simp [labels,partOf]

omit [Fintype I] [Fintype J] in
theorem Layout.part_grow (u : Extends A B) (i) : l.partOf A i ⊆ l.partOf B i := by
  intro j a
  simp only [partOf,mem_filter,mem_univ,true_and] at a ⊢
  exact u (l.sites (.inl (i,j))) a

omit [Fintype I] [Fintype J] in
theorem Layout.part_all (i) : l.partOf (fun _ => true) i = univ := by
  ext t; simp [partOf,l.head_eq]

def Layout.nextPath (B : Sites I → Bool) (h : Fin n → List Mask) (i) :=
  l.partOf B i :: h i

structure Layout.Paths (A : Sites I → Bool) (k : ℕ) (h : Fin n → List Mask) : Prop where
  nested : ∀ i, Nested (h i)
  length : ∀ i, (h i).length + k = 3
  curr_eq : ∀ i, curr (h i) = l.partOf A i

omit [Fintype I] [Fintype J] in
theorem Layout.empty_paths : l.Paths (fun _ => false) 3 (fun _ => []) := by
  refine ⟨fun _ => trivial,fun _ => rfl,?_⟩
  intro i
  ext t; simp [partOf,l.head_eq,curr]

omit [Fintype I] [Fintype J] in
theorem Layout.next_paths (p : l.Paths A (k+1) h) (u : Extends A B) :
    l.Paths B k (l.nextPath B h) := by
  refine ⟨fun i => ⟨p.nested i,?_⟩,fun i => ?_,fun _ => rfl⟩
  · rw [p.curr_eq]
    exact l.part_grow u i
  simp only [nextPath,List.length_cons]
  have t := p.length i
  omega

def Layout.Permitted (F : Sites I → Z → Bra) :=
  (∀ i, Frame (F i)) ∧ ∀ i, Route.Good ((l.groups F).1 i)

def Layout.capital (pad : Z) (h : Fin n → List Mask) (A : Sites I → Bool)
    (F : Sites I → Z → Bra) (y : Sites I → Z) :=
  (∏ i, Route.score pad (h i) ((l.groups F).1 i) ((l.groups y).1 i)) *
    (∏ j, rear pad ((l.groups A).2 j) ((l.groups F).2 j) ((l.groups y).2 j))

assert_kernel_only Layout.next_paths

end
end TetraStereo.Clar.Hidden
