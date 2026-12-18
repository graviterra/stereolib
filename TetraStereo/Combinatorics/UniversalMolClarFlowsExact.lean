import TetraStereo.Combinatorics.UniversalMolClarFlowsWords

/-! # Exact incidence counts from a ternary weighted sweep

For every finite patch with duplicate-free rows, the additive
target forces each left label to appear twice. By Hall every
successful assignment arises from a pair of perfect matchings.
Different decompositions yield the same incidence column.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

open Columns
open scoped Classical
noncomputable section

variable {n : ℕ} {g : Patch (Fin n)}

theorem ordered_pair {x y : Fin n × Fin n}
    (a : x.1 ≤ x.2) (b : y.1 ≤ y.2)
    (e : s(x.1,x.2) = s(y.1,y.2)) : x = y := by
  rcases Sym2.eq_iff.mp e with ⟨p,q⟩|⟨p,q⟩
  · exact Prod.ext p q
  rw [p,q] at a
  exact Prod.ext (p.trans (a.antisymm b)) (q.trans (b.antisymm a))

theorem realize {f : Word n} (h : Balanced f)
    (ok : ∀ i, f i ∈ choices (g.right i)) :
    ∃ d : Double g.edge, word d = f := by
  obtain ⟨P,Q,t⟩ := decompose h
  have e (i) : g.edge i (P i) ∧ g.edge i (Q i) ∧ code P Q i = s((f i).1,(f i).2) := by
    obtain ⟨a,b,_⟩ := mem_choices (ok i)
    rcases t i with ⟨x,y⟩|⟨x,y⟩
    · rw [code,x,y]
      exact ⟨a,b,rfl⟩
    rw [code,x,y]
    exact ⟨b,a,Sym2.eq_swap⟩
  let d : Double g.edge := ⟨code P Q,⟨(P,Q),fun i => (e i).1,fun i => (e i).2.1,rfl⟩⟩
  refine ⟨d,funext fun i => ?_⟩
  exact ordered_pair (mem_choices (word_mem d i)).2.2 (mem_choices (ok i)).2.2
    ((word_code d i).trans (e i).2.2)

def search (g : Patch (Fin n)) :=
  paths (fee baseThree) ((List.finRange n).map fun i => choices (g.right i))
    (target (baseThree (n := n)))

theorem exhaustive (g : Patch (Fin n)) :
    univ.image (fun d : Double g.edge => (List.finRange n).map (word d)) =
      (search g).toFinset := by
  ext p
  rw [mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨d,_,rfl⟩
    rw [search,← weight_conserved baseThree d]
    exact paths_mem _ _ _ (word_mem d) _
  intro h
  obtain ⟨f,e,m,c⟩ := assignment (fee baseThree) (fun i => choices (g.right i))
    (fun i => (i,i)) (List.nodup_finRange n) h
  obtain ⟨d,u⟩ := realize (g := g) (balanced_of_cost c) (fun i => m _ (List.mem_finRange i))
  exact ⟨d,mem_univ _,by rw [u,e]⟩

theorem search_nodup (nd : ∀ i, (g.right i).Nodup) : (search g).Nodup := by
  apply paths_nodup
  intro row h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact choices_nodup (nd i)

theorem cardinality (g : Patch (Fin n)) (nd : ∀ i, (g.right i).Nodup) :
    Nat.card (Double g.edge) = count (fees baseThree g) (target (baseThree (n := n))) := by
  have e := congrArg Finset.card (exhaustive g)
  rw [card_image_of_injective _ (word_injective g),card_univ,
    List.toFinset_card_of_nodup (search_nodup nd),search,paths_length,List.map_map] at e
  rw [Nat.card_eq_fintype_card,count_eq]
  exact e

theorem exact50 : Nat.card (Double Patch50.G.edge) = 90086 :=
  (cardinality Patch50.G (by decide +kernel)).trans checked50

assert_kernel_only realize
assert_kernel_only exhaustive
assert_kernel_only cardinality
assert_kernel_only exact50
end
end TetraStereo.Clar.Flows
