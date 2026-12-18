import TetraStereo.Combinatorics.UniversalMolResonanceOctahedronDeletion

/-!
# Nineteen surviving subgraphs on the labelled octahedron

List the allowed missing sets by taking the union of the power sets of
the six opposite edge pairs. This avoids a scan of all 4096 subgraphs.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
open Finset

def losses : Finset (Finset Edge) := univ.biUnion fun k : Fin 6 =>
  ({(twins k).1,(twins k).2} : Finset Edge).powerset

def retained (Q : Finset Edge) := model.filter fun e => decide (e ∉ Q)

theorem exact_losses (Q : Finset Edge) :
    (Q ⊆ model.toFinset ∧ Ambiguous (retained Q)) ↔ Q ∈ losses := by
  simp only [survives,losses,mem_biUnion,mem_univ,true_and,mem_powerset]
  constructor
  · rintro ⟨sub,k,h⟩
    refine ⟨k,?_⟩
    intro e he
    by_contra no
    have inside : e ∈ model := List.mem_toFinset.mp (sub he)
    have ho : e ∈ outside k := by
      simp at no
      simp [outside,inside,no.1,no.2]
    have hr := h e ho
    simp [retained,he] at hr
  rintro ⟨k,sub⟩
  constructor
  · intro e he
    have hh := sub he
    simp only [mem_insert,mem_singleton] at hh
    exact List.mem_toFinset.mpr ((partition e).mpr ⟨k,hh⟩)
  refine ⟨k,?_⟩
  intro e he
  simp [outside] at he
  apply List.mem_filter.mpr
  refine ⟨he.1,decide_eq_true ?_⟩
  intro q
  have h := sub q
  simp only [mem_insert,mem_singleton] at h
  exact h.elim he.2.1 he.2.2

theorem tally : model.toFinset.powerset.card = 4096 ∧ losses.card = 19 ∧
    (losses.filter fun q => q.card = 0).card = 1 ∧
    (losses.filter fun q => q.card = 1).card = 12 ∧
    (losses.filter fun q => q.card = 2).card = 6 := by
  rw [Finset.card_powerset]
  decide +kernel

assert_kernel_only exact_losses
assert_kernel_only tally
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
