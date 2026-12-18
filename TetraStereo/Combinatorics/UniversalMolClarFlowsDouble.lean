import TetraStereo.Combinatorics.UniversalMolClarFlowsPaths
import TetraStereo.Combinatorics.UniversalMolClarFlowsCost
import TetraStereo.Combinatorics.UniversalMolClarColumns

/-! # Twice-covered left sites give a conserved weight

An incidence column records unordered pairs. Order each pair
locally to recover a word in the search without choosing a
global coloring of its alternating cycles.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

open Columns
noncomputable section

variable {n : ℕ} {g : Patch (Fin n)}

def arrange (j k : Fin n) := if j ≤ k then (j,k) else (k,j)

theorem arrange_mem {l : List (Fin n)} {j k : Fin n} (a : j ∈ l) (b : k ∈ l) :
    arrange j k ∈ choices l := by
  rw [arrange,choices,List.mem_flatMap]
  split
  next h => exact ⟨j,a,List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨b,decide_eq_true h⟩,rfl⟩⟩
  next h => exact ⟨k,b,List.mem_map.mpr ⟨j,List.mem_filter.mpr
    ⟨a,decide_eq_true (le_of_not_ge h)⟩,rfl⟩⟩

theorem fee_arrange (w : Fin n → ℕ) (j k : Fin n) :
    fee w (arrange j k) = w j + w k := by
  rw [arrange]
  split
  · rfl
  exact add_comm _ _

def word (d : Double g.edge) (i : Fin n) :=
  arrange ((pair d).1 i) ((pair d).2 i)

theorem word_mem (d : Double g.edge) (i : Fin n) :
    word d i ∈ choices (g.right i) :=
  arrange_mem (d.property.choose_spec.1 i) (d.property.choose_spec.2.1 i)

theorem word_code (d : Double g.edge) (i : Fin n) :
    s((word d i).1,(word d i).2) = d.val i := by
  have e : code (pair d).1 (pair d).2 = d.val := d.property.choose_spec.2.2
  rw [← e,code,word,arrange]
  split
  · rfl
  exact Sym2.eq_swap

theorem word_injective (g : Patch (Fin n)) :
    Function.Injective fun d : Double g.edge => (List.finRange n).map (word d) := by
  intro d e h
  apply Subtype.ext
  funext i
  rw [← word_code,← word_code,List.map_inj_left.mp h i (List.mem_finRange _)]

theorem fin_sum (f : Fin n → ℕ) : ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n),List.toFinset_finRange]

theorem weight_conserved (w : Fin n → ℕ) (d : Double g.edge) :
    ((List.finRange n).map (fee w ∘ word d)).sum = target w := by
  rw [target,fin_sum,fin_sum]
  simp only [Function.comp_apply,word,fee_arrange,sum_add_distrib]
  rw [Equiv.sum_comp (pair d).1 w,Equiv.sum_comp (pair d).2 w,two_mul]

theorem double_bound (g : Patch (Fin n)) (w : Fin n → ℕ) :
    Nat.card (Double g.edge) ≤ count (fees w g) (target w) := by
  classical
  exact paths_bound (fee w) (fun i => choices (g.right i)) word (List.finRange n)
    (target w) word_mem (weight_conserved w) (word_injective g)

assert_kernel_only word_injective
assert_kernel_only weight_conserved
assert_kernel_only double_bound
end
end TetraStereo.Clar.Flows
