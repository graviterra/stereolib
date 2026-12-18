import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredPauli

/-! # Passing a finite sum of independently chosen continuation values to its infimum -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

theorem choose_infimum {K : Type*} {a : ℝ} (E : Finset K) (S : K → Set ℝ)
    (ne : ∀ i, (S i).Nonempty)
    (h : ∀ f : K → ℝ, (∀ i, f i ∈ S i) → a ≤ ∑ i ∈ E, f i) :
    a ≤ ∑ i ∈ E, sInf (S i) := by
  induction E using Finset.induction_on generalizing a with
  | empty =>
    choose f u using ne
    simpa using h f u
  | @insert i E hi ih =>
    rw [sum_insert hi,add_comm,←sub_le_iff_le_add]
    refine ih (fun f u => ?_)
    rw [sub_le_comm]
    apply le_csInf (ne i)
    intro x hx
    have p : ∀ j, Function.update f i x j ∈ S j := by
      intro j
      by_cases e : j = i
      · subst j
        rwa [Function.update_self]
      simp only [Function.update_of_ne e,u]
    have d := h _ p
    have e : ∑ j ∈ E, Function.update f i x j = ∑ j ∈ E, f j :=
      sum_congr rfl fun j hj => Function.update_of_ne (show j ≠ i from fun t => hi (t ▸ hj)) _ _
    rw [sum_insert hi,Function.update_self,e] at d
    linarith

assert_kernel_only choose_infimum

end Stored

end
end TetraStereo.Clar.Hidden
