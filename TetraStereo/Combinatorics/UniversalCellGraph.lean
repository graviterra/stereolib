import TetraStereo.Combinatorics.UniversalCellGraphEdge

/-!
# A quantifier-free connectivity relation for a family of finite covers

At each parameter, a label is reached if its piece contains the source
or touches a previously reached piece. After k rounds for k labels,
the target must belong to a reached piece. Empty pieces and repeated
labels are harmless.

The executable construction takes the table of symbolic edge tests
once and combines rows against the previous vector of formulas. A later
traversal of an expanded formula tree can still be expensive.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Energy.ComponentCount Set

variable {α β ι : Type}

namespace Cover

def dot (p q : List (Formula β)) : Formula β :=
  Formula.any (List.zipWith Formula.and p q) id

theorem dot_iff (L : List ι) (p q : ι → Formula β) (b : β → ℝ) :
    (dot (L.map p) (L.map q)).Holds b ↔ ∃ i ∈ L, (p i).Holds b ∧ (q i).Holds b := by
  simp [dot,List.zipWith_self]

def propagate (initial : List (Formula β)) (rows : List (List (Formula β))) :
    ℕ → List (Formula β)
  | 0 => initial
  | n+1 =>
    let previous := propagate initial rows n
    List.zipWith (fun seed row => seed.or (dot previous row)) initial rows

variable (L : List ι) (seed : ι → Formula β) (edge : ι → ι → Formula β)

private def label : ℕ → ι → Formula β
  | 0, i => seed i
  | n+1, i => .or (seed i) (dot (L.map (label n)) (L.map fun j => edge j i))

private theorem propagate_eq (n : ℕ) :
    propagate (L.map seed) (L.map fun i => L.map fun j => edge j i) n =
      L.map (label L seed edge n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [propagate,ih]
    simp only [List.zipWith_map,List.zipWith_self]
    rfl

variable {X : Type} [TopologicalSpace X] (S : ι → Set X) (x : X) (b : β → ℝ)
  (init : ∀ i, (seed i).Holds b ↔ x ∈ S i)
  (adj : ∀ i j, (edge i j).Holds b ↔ Contact (S i) (S j))

include init adj

private theorem label_iff (n : ℕ) (i : ι) :
    i ∈ L ∧ (label L seed edge n i).Holds b ↔ i ∈ wave L S x n := by
  induction n generalizing i with
  | zero => exact and_congr_right fun _ => init i
  | succ n ih =>
    rw [label,Formula.Holds,dot_iff,init,wave,mem_setOf_eq]
    apply and_congr_right
    intro _
    apply or_congr_right
    apply exists_congr
    intro j
    rw [← and_assoc,ih,adj]

theorem dot_propagate_iff (target : ι → Formula β) (y : X)
    (final : ∀ i, (target i).Holds b ↔ y ∈ S i)
    (pieces : ∀ i ∈ L, IsPreconnected (S i)) :
    (dot (propagate (L.map seed) (L.map fun i => L.map fun j => edge j i) L.length)
      (L.map target)).Holds b ↔ y ∈ connectedComponentIn (⋃ i ∈ L, S i) x := by
  rw [propagate_eq,dot_iff,component_eq L S x pieces,mem_iUnion₂]
  apply exists_congr
  intro i
  rw [← and_assoc,label_iff L seed edge S x b init adj,final,exists_prop]

assert_kernel_only dot_propagate_iff

end Cover

variable [DecidableEq α] [DecidableEq β] (xs : List α)
  (cells : List (Formula (α ⊕ β))) (x y : α → Expr β) (r : β)

/-- Keep the parameter names free. The filler r can be any parameter. -/
def connect : Formula β :=
  let rows := cells.map fun c => cells.map fun d => edgeF xs r d c
  Cover.dot (Cover.propagate (cells.map (endpointF x r)) rows cells.length)
    (cells.map (endpointF y r))

theorem connect_iff [Fintype α] (b : β → ℝ) (full : ∀ i, i ∈ xs)
    (pieces : ∀ c ∈ cells, IsPreconnected (fibre c b)) :
    (connect xs cells x y r).Holds b ↔
      (fun i => (y i).eval b) ∈ connectedComponentIn
        (⋃ c ∈ cells, fibre c b) (fun i => (x i).eval b) :=
  Cover.dot_propagate_iff cells (endpointF x r) (edgeF xs r) (fun c => fibre c b)
    (fun i => (x i).eval b) b (fun c => endpointF_iff x r c b)
    (fun c d => edgeF_iff xs full r c d b) (endpointF y r) (fun i => (y i).eval b)
    (fun c => endpointF_iff y r c b) pieces

assert_kernel_only connect_iff

end TetraStereo.Combinatorics.Universal.Cell
