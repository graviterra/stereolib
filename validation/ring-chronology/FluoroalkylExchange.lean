import FluoroalkylCut
import TetraStereo.UniversalProof.NextFrontier.NativePhysicalChildTransport

/-! Exact ligand exchange at the middle opening of 1-butyl-2-fluorocyclooctane. -/
namespace FluoroalkylExchange
open TetraStereo.OneCenter RawMolecule FluoroalkylCut
open TetraStereo.UniversalProof.NativePhysicalChildTransport

private def graph := opened ⟨2,by decide⟩
/-- An unlisted index is fixed. The first four exchanges are carbons
and the remaining nine are their corresponding explicit hydrogens. -/
private def pairs : List (Nat × Nat) :=
  [(1,8),(2,9),(3,10),(13,11),(16,29),(17,30),(18,31),(19,32),(20,33),(21,34),
   (38,35),(39,36),(40,37)]

private def exchange : List (Nat × Nat) → (Nat ≃ Nat)
  | [] => Equiv.refl _
  | (a,b)::xs => (Equiv.swap a b).trans (exchange xs)

private theorem fixed {i : Nat} (xs : List (Nat × Nat)) (outside : ∀ p ∈ xs, i ≠ p.1 ∧ i ≠ p.2) :
    exchange xs i = i := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    simp only [exchange,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (outside _ List.mem_cons_self).1
      (outside _ List.mem_cons_self).2]
    exact ih (fun p hp => outside p (List.mem_cons_of_mem _ hp))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tied_exchange : ∃ σ : Nat ≃ Nat, RawAutomorphism graph σ ∧
    σ 0 = 0 ∧ σ 7 = 7 ∧ σ 15 = 15 ∧ σ 1 = 8 ∧ σ 8 = 1 := by
  refine ⟨exchange pairs,⟨?_,?_⟩,by decide,by decide,by decide,by decide,by decide⟩
  · have bounded : ∀ i : Fin 44, graph.atomAt? (exchange pairs i.val) = graph.atomAt? i.val := by decide +kernel
    intro i
    by_cases lt : i < 44
    · exact bounded ⟨i,lt⟩
    · rw [fixed pairs]
      intro p hp
      have small : ∀ p ∈ pairs, p.1 < 44 ∧ p.2 < 44 := by decide
      have := small p hp
      omega
  · decide +kernel

end FluoroalkylExchange
assert_kernel_only FluoroalkylExchange.tied_exchange
