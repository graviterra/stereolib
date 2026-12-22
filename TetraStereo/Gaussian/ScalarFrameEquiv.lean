import TetraStereo.Gaussian.ScalarFrameInverse

/-!
# Graviterra — the two predicate lattices agree after grouping coordinates

This is an order isomorphism, including rank limits. Each predicate
of arity J in the full diagram corresponds to one of arity J × I
in the shared diagram. Rank and rank distance scale by the number of
components I. No identification of the centers is needed.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable
open Cycle (mask broadcast split_insert full empty)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem common_keeps (e : Selector I) : Preserves (shared u hu I) (frame u hu e) := by
  apply ((raw u hu I).arithmetic_preserves (Reconstruction.asLinear (frame u hu e))
    (has_graph _ (frameStage u hu e))).mp
  rintro _ ⟨a,rfl⟩ _ ⟨f,hf,rfl⟩
  refine ⟨fun m w j i => (e i).elim 0 (f m w j),?_,rfl⟩
  intro m w j i
  change (e i).elim 0 (f m w j) ∈ (tested (sensorsB I a) (sensorsP I a) m i).upper
  cases e i with
  | none => exact AddSubgroup.zero_mem _
  | some k => exact hf m w j k

theorem by_components {Q : Set (J → V I u hu)} (hq : (shared u hu I).has Q)
    (v : J → V I u hu) : v ∈ Q ↔ ∀ i : I, broadcast u hu i ∘ v ∈ Q := by
  classical
  refine ⟨fun h _ => common_keeps u hu _ hq _ h,fun h => ?_⟩
  have ha := (raw u hu I).inside hq
  have a (s : Finset I) : mask u hu s ∘ v ∈ Q := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show mask u hu (∅ : Finset I) ∘ v = 0 from funext fun j => empty _ _ _]
      exact (ambient _).zero ha
    | @insert i s hi ih =>
      have m : mask u hu {i} ∘ broadcast u hu i ∘ v ∈ Q := common_keeps u hu _ hq _ (h i)
      have add := (ambient _).diff ha ih ((ambient _).diff ha ((ambient _).zero ha) m)
      rw [zero_sub,sub_neg_eq_add] at add
      rwa [show mask u hu (insert i s) ∘ v =
        mask u hu s ∘ v + mask u hu {i} ∘ broadcast u hu i ∘ v from
          funext fun _ => split_insert _ _ _ hi]
  have b := a Finset.univ
  rwa [show mask u hu Finset.univ ∘ v = v from funext fun j => full _ _ _] at b

theorem encodes {Q : Set (J × I → V I u hu)} (hq : (shared u hu I).has Q) :
    amp (decode Q) = Q := by
  ext v
  change (∀ i, encode (row i v) ∈ Q) ↔ _
  simp only [encode_row]
  exact (by_components u hu hq v).symm

def lattice (I J : Type) [Fintype I] [Nonempty I] [Fintype J] [Module ℚ (V I u hu)] :
    {P : Set (J → V I u hu) // (observed I u hu).has P} ≃o
    {Q : Set (J × I → V I u hu) // (shared u hu I).has Q} where
  toFun p := ⟨amp p.val,reduce u hu p.property⟩
  invFun q := ⟨decode q.val,recover u hu q.property⟩
  left_inv p := Subtype.ext (decodes p.val)
  right_inv q := Subtype.ext (encodes u hu q.property)
  map_rel_iff' := inclusion

theorem shared_iff {Q : Set (J × I → V I u hu)} :
    (shared u hu I).has Q ↔ ∃ P, (observed I u hu).has P ∧ amp P = Q :=
  ⟨fun h => ⟨_,recover u hu h,encodes u hu h⟩,
    by rintro ⟨P,h,rfl⟩; exact reduce u hu h⟩

#print axioms common_keeps
#print axioms by_components
#print axioms encodes
#print axioms lattice
#print axioms shared_iff

end Graviterra.Gaussian.Fold
end
