import TetraStereo.Combinatorics.UniversalPackingGraph
import TetraStereo.Combinatorics.UniversalPackingNeighbors

/-!
# From a finite distance graph to a regular reconstruction order

The graph can have overlapping cycles of any lengths. A proposed list is
read from its tail. Each edge is assigned to the later of its two sites.
The criterion is independence of the local directions at the given drawing.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

namespace Net

variable (G : Net I) [DecidableRel G.edge]

def rows : List I → List (Step I)
  | [] => []
  | i::xs => (makeStep G.sq i (G.earlier i xs)).toList ++ rows xs

def Independent (p : I → V) : List I → Prop
  | [] => True
  | i::xs =>
    LinearIndependent ℝ (fun j : {j // j ∈ G.earlier i xs} => p j.val-p i) ∧ Independent p xs

theorem independent_of_height {p : I → V} (h : G.Nonacute p) {d : V} {xs : List I}
    (lt : xs.Pairwise (fun i j => ⟪d,p j⟫_ℝ < ⟪d,p i⟫_ℝ)) : G.Independent p xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp lt
    exact ⟨G.lower_independent h a,ih b⟩

theorem rows_length (xs : List I) : (G.rows xs).length ≤ xs.length - 1 := by
  induction xs with
  | nil => simp [rows]
  | cons i xs ih =>
    cases xs with
    | nil => simp [rows,earlier,makeStep]
    | cons j ys =>
      rw [rows,List.length_append]
      have h : (makeStep G.sq i (G.earlier i (j::ys))).toList.length ≤ 1 := Option.length_toList_le
      simp only [List.length_cons] at ih ⊢
      omega

structure Schedule (p : I → V) (xs : List I) : Prop where
  ordered : Ordered (G.rows xs)
  regular : Regular (G.rows xs) p
  inside : ∀ t ∈ G.rows xs, t.site ∈ xs ∧ t.pins.uses ⊆ xs
  exactness : ∀ q, Satisfies (G.rows xs) q ↔ G.On xs q

theorem schedule {p : I → V} {xs : List I} (nd : xs.Nodup) (ok : G.Independent p xs) :
    G.Schedule p xs := by
  induction xs with
  | nil =>
    refine ⟨by simp [rows,Ordered],by simp [rows,Regular],by simp [rows],?_⟩
    simp [rows,Satisfies,On]
  | cons i xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [Independent] at ok
    have s := ih nd ok.2
    have sub : G.earlier i xs ⊆ xs := fun _ h => (G.mem_earlier.mp h).1
    have spec := makeStep_spec G.sq i (G.earlier i xs) p (nd.filter _) ok.1
    have a := spec.1
    have b := spec.2
    refine ⟨?_,?_,?_,?_⟩
    · rw [rows]
      cases e : makeStep G.sq i (G.earlier i xs) with
      | none => exact s.ordered
      | some r =>
        obtain ⟨u,v,_⟩ := a r e
        change Ordered (r::G.rows xs)
        rw [Ordered,u,v]
        refine ⟨fun g => fresh (sub g),?_,s.ordered⟩
        intro t ht
        have g := s.inside t ht
        exact ⟨fun eq => fresh (eq ▸ g.1),fun k => fresh (g.2 k)⟩
    · intro r hr
      rw [rows,List.mem_append,Option.mem_toList] at hr
      rcases hr with h|h
      · rw [(a r h).1]
        exact (a r h).2.2
      exact s.regular r h
    · intro r hr
      rw [rows,List.mem_append,Option.mem_toList] at hr
      rcases hr with h|h
      · rw [(a r h).1,(a r h).2.1]
        exact ⟨List.mem_cons_self,fun _ h' => List.mem_cons_of_mem _ (sub h')⟩
      obtain ⟨u,v⟩ := s.inside r h
      exact ⟨List.mem_cons_of_mem _ u,fun _ h' => List.mem_cons_of_mem _ (v h')⟩
    intro q
    rw [rows,on_cons,← s.exactness,← b]
    simp only [Satisfies,List.mem_append,Option.mem_toList]
    exact ⟨fun g => ⟨fun r h => g r (.inl h),fun r h => g r (.inr h)⟩,
      fun ⟨g,k⟩ r h => h.elim (g r) (k r)⟩

assert_kernel_only rows_length
assert_kernel_only independent_of_height
assert_kernel_only schedule
end Net
end
end TetraStereo.Combinatorics.Universal.Packing
