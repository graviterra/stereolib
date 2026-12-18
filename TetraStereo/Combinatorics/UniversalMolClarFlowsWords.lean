import TetraStereo.Combinatorics.UniversalMolClarFlowsHall

/-! # No duplicates and no missing paths

The search records the selected pairs themselves. Equality of
their costs does not identify distinct choices. Every successful
path is the list of values of an assignment to the rows.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

variable {I A : Type*} {n : ℕ}

theorem mem_choices {l : List (Fin n)} {x : Fin n × Fin n} (h : x ∈ choices l) :
    x.1 ∈ l ∧ x.2 ∈ l ∧ x.1 ≤ x.2 := by
  obtain ⟨j,a,b⟩ := List.mem_flatMap.mp h
  obtain ⟨k,c,rfl⟩ := List.mem_map.mp b
  obtain ⟨m,t⟩ := List.mem_filter.mp c
  exact ⟨a,m,of_decide_eq_true t⟩

theorem choices_nodup {l : List (Fin n)} (nd : l.Nodup) : (choices l).Nodup := by
  rw [choices,List.nodup_flatMap]
  constructor
  · intro j _
    apply List.Nodup.map_on _ (nd.filter _)
    exact fun _ _ _ _ e => congrArg Prod.snd e
  apply nd.pairwise_of_forall_ne
  intro j _ k _ ne
  simp only [Function.onFun,List.disjoint_iff_ne]
  intro a ha b hb eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  exact ne (congrArg Prod.fst eq)

theorem paths_nodup (w : A → ℕ) (rows : List (List A)) (u : ℕ)
    (nd : ∀ row ∈ rows, row.Nodup) : (paths w rows u).Nodup := by
  induction rows generalizing u with
  | nil => rw [paths]; split <;> simp
  | cons row rows ih =>
    have tail (v : ℕ) := ih v (fun l m => nd l (List.mem_cons_of_mem _ m))
    rw [paths,List.nodup_flatMap]
    constructor
    · intro x _
      split
      · apply List.Nodup.map_on _ (tail _)
        exact fun _ _ _ _ e => (List.cons.inj e).2
      simp
    apply (nd row (List.mem_cons_self ..)).pairwise_of_forall_ne
    intro x _ y _ ne
    simp only [Function.onFun,List.disjoint_iff_ne]
    split
    · split
      · intro a ha b hb eq
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        exact ne (List.cons.inj eq).1
      simp
    simp

theorem assignment [DecidableEq I] (w : A → ℕ) (rows : I → List A) (init : I → A)
    {L : List I} (nd : L.Nodup) {u : ℕ} {p : List A} (hp : p ∈ paths w (L.map rows) u) :
    ∃ f : I → A, L.map f = p ∧ (∀ i ∈ L, f i ∈ rows i) ∧ (L.map (w ∘ f)).sum = u := by
  induction L generalizing u p with
  | nil =>
    by_cases z : u = 0
    · simp [paths,z] at hp
      exact ⟨init,by simp [hp,z]⟩
    simp [paths,z] at hp
  | cons i L ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,paths,List.mem_flatMap] at hp
    obtain ⟨x,ok,m⟩ := hp
    by_cases le : w x ≤ u
    · rw [if_pos le,List.mem_map] at m
      obtain ⟨q,hq,rfl⟩ := m
      obtain ⟨f,e,h,c⟩ := ih rest hq
      let g := Function.update f i x
      have onL (j : I) (a : j ∈ L) : g j = f j :=
        Function.update_of_ne (show j ≠ i from fun z => out (z ▸ a)) ..
      have here : g i = x := Function.update_self ..
      refine ⟨g,?_,?_,?_⟩
      · rw [List.map_cons,here,List.map_congr_left onL,e]
      · intro j a
        rcases List.mem_cons.mp a with rfl|m
        · rwa [here]
        rw [onL _ m]
        exact h _ m
      have off : L.map (w ∘ g) = L.map (w ∘ f) :=
        List.map_congr_left fun j a => congrArg w (onL j a)
      rw [List.map_cons,off,List.sum_cons,Function.comp_apply,here,c,Nat.add_sub_of_le le]
    simp [le] at m

assert_kernel_only choices_nodup
assert_kernel_only paths_nodup
assert_kernel_only assignment
end TetraStereo.Clar.Flows
