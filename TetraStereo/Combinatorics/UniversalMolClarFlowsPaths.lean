import TetraStereo.Combinatorics.UniversalMolClarFlowsInvariant

/-! # A bound from a conserved additive statistic

If each object injectively selects one entry per row, and the
selected costs always sum to a prescribed target, then the
computed count bounds the number of objects. The converse is
unnecessary. Distinct local choices may have equal costs.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

variable {I A X : Type*}

def paths (w : A → ℕ) : List (List A) → ℕ → List (List A)
  | [], u => if u = 0 then [[]] else []
  | row :: rows, u => row.flatMap fun x =>
      if w x ≤ u then (paths w rows (u-w x)).map (x :: ·) else []

theorem paths_length (w : A → ℕ) (rows : List (List A)) (u : ℕ) :
    (paths w rows u).length = ways (rows.map (List.map w)) u := by
  induction rows generalizing u with
  | nil => by_cases z : u = 0 <;> simp [paths,ways,zeroCost,z]
  | cons row rows ih =>
    rw [paths,List.length_flatMap,List.map_cons,ways,branch,List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    by_cases h : w x ≤ u <;> simp [h,Function.comp,payment,ih]

theorem paths_mem (w : A → ℕ) (rows : I → List A) (f : I → A)
    (ok : ∀ i, f i ∈ rows i) (L : List I) :
    L.map f ∈ paths w (L.map rows) (L.map (w ∘ f)).sum := by
  induction L with
  | nil => simp [paths]
  | cons i L ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,Function.comp_apply,paths,
      List.mem_flatMap]
    refine ⟨f i,ok i,?_⟩
    rw [if_pos (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨_,ih,rfl⟩

theorem paths_bound [Finite X] (w : A → ℕ) (rows : I → List A)
    (f : X → I → A) (L : List I) (u : ℕ)
    (ok : ∀ x i, f x i ∈ rows i)
    (cost : ∀ x, (L.map (w ∘ f x)).sum = u)
    (inj : Function.Injective fun x => L.map (f x)) :
    Nat.card X ≤ count (L.map fun i => (rows i).map w) u := by
  classical
  letI := Fintype.ofFinite X
  have sub : univ.image (fun x => L.map (f x)) ⊆ (paths w (L.map rows) u).toFinset := by
    intro l a
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    apply List.mem_toFinset.mpr
    rw [← cost x]
    exact paths_mem w rows (f x) (ok x) L
  have le := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ inj,card_univ,paths_length,List.map_map] at le
  rw [Nat.card_eq_fintype_card,count_eq]
  exact le

assert_kernel_only paths_length
assert_kernel_only paths_mem
assert_kernel_only paths_bound
end TetraStereo.Clar.Flows
