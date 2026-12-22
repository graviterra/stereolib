import TetraStereo.Gaussian.ScalarCycleCuts

/-!
# Graviterra — shared predicates are tested on individual components

The repeated-coordinate vectors form the common fixed space of all
broadcasts. A family in this space can be assembled into a vector
with the prescribed repeated coordinates.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Function Set Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "B" => broadcast u hu

theorem off_mask (x : V I u hu) {s : Finset I} {i : I} (h : i ∉ s) :
    B i (mask u hu s x) = 0 := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw,broadcast_raw,← (realize (model I u hu)).map_zero]
  apply congrArg
  funext n w j
  simp [h]
  rfl

theorem assemble (x : I → V I u hu) (hx : ∀ i, B i (x i) = x i) :
    ∃ y : V I u hu, ∀ i, B i y = x i := by
  refine ⟨∑ i, mask u hu {i} (x i),fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single i,at_mask u hu _ (Finset.mem_singleton_self _),hx]
  · intro j _ h
    exact off_mask u hu _ (by simpa using Ne.symm h)
  simp

theorem ext_broadcast {x y : V I u hu} (h : ∀ i, B i x = B i y) : x = y := by
  apply sub_eq_zero.mp
  apply separate u hu
  intro i
  rw [map_sub,h i,sub_self]

theorem all_components (n : ℕ) [Module ℚ (V (Copies n) u hu)]
    {J : Type} [Fintype J] {P : Set (J → V (Copies n) u hu)}
    (hp : (shared n u hu).has P) (v : J → V (Copies n) u hu) :
    v ∈ P ↔ ∀ i : Copies n, B i ∘ v ∈ P := by
  refine ⟨fun h _ => keep n u hu _ hp _ h,fun h => ?_⟩
  have ha := (raw n u hu).inside hp
  have a (s : Finset (Copies n)) : mask u hu s ∘ v ∈ P := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show mask u hu (∅ : Finset (Copies n)) ∘ v = 0 from funext fun j => empty _ _ _]
      exact (ambient _).zero ha
    | @insert i s hi ih =>
      have m : mask u hu {i} ∘ B i ∘ v ∈ P := keep n u hu _ hp _ (h i)
      have add := (ambient _).diff ha ih ((ambient _).diff ha ((ambient _).zero ha) m)
      rw [zero_sub,sub_neg_eq_add] at add
      rwa [show mask u hu (insert i s) ∘ v =
        mask u hu s ∘ v + mask u hu {i} ∘ B i ∘ v from funext fun _ => split_insert _ _ _ hi]
  have b := a Finset.univ
  rwa [show mask u hu Finset.univ ∘ v = v from funext fun j => full _ _ _] at b

#print axioms off_mask
#print axioms assemble
#print axioms ext_broadcast
#print axioms all_components

end Graviterra.Gaussian.Cycle
end
