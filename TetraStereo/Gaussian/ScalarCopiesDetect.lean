import TetraStereo.Gaussian.ScalarCopiesCounts

/-!
# Graviterra — intrinsic witnesses for the three kinds of components

The first two kinds are ordinary eigenspaces. The third is present
exactly when the product of the two linear factors is nonzero.
These tests use no ranks and no component projections.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable

section
variable {V : Type} [AddCommGroup V] {X Y : V → V} {x : V} {b : Option Bool}

def test (b : Option Bool) (X : V → V) (x : V) : Prop :=
  match b with
  | some false => x ≠ 0 ∧ X x = x
  | some true => x ≠ 0 ∧ X x = x+x
  | none => X (X x - x) ≠ (X x - x) + (X x - x)

theorem test_map [Module ℚ V] (g : V ≃ₗ[ℚ] V) (h : ∀ x, g (X x) = Y (g x))
    (a : test b X x) : test b Y (g x) := by
  cases b with
  | some i =>
    cases i
    · exact ⟨fun e => a.1 (g.injective (e.trans g.map_zero.symm)),(h _).symm.trans (congrArg g a.2)⟩
    exact ⟨fun e => a.1 (g.injective (e.trans g.map_zero.symm)),
      (h _).symm.trans ((congrArg g a.2).trans (map_add g _ _))⟩
  | none =>
    intro e
    apply a
    apply g.injective
    rw [h,map_add,map_sub,h]
    exact e

end

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V (Copies n) u hu)] {s t : Finset (Copies n)}
local notation "W" => V (Copies n) u hu
local notation "B" => broadcast u hu
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => tripleAction u hu s t

omit [Module ℚ (V (Copies n) u hu)] in
theorem nonzero_broadcast : ∃ x : W, ∀ i : Copies n, B i x = x ∧ x ≠ 0 := by
  letI : Nontrivial W := Cardinal.one_lt_iff_nontrivial.mp (by
    rw [card_space]
    exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  obtain ⟨i,hi⟩ := not_forall.mp (mt (separate u hu x) hx)
  exact ⟨B i x,fun j => ⟨broadcast_twice u hu x j i,hi⟩⟩

theorem detect (b c : Option Bool) (y : W) :
    test b (letter n u hu c) y ↔ b = c ∧ y ≠ 0 := by
  have f (x : W) (e : U₀ x = x) : x = 0 := no_coincidence n u hu (old_id n u hu) _ e.symm
  have g (x : W) (e : U₀ x = x+x) : x = 0 :=
    no_coincidence n u hu (twice_old (raw n u hu).linear) _ e.symm
  have r : U₀ (U₀ y-y) = (U₀ y-y)+(U₀ y-y) ↔ y = 0 := by
    refine ⟨fun h => f y (sub_eq_zero.mp (g _ h)),?_⟩
    rintro rfl
    simp
  have a : U₀ y = y ↔ y = 0 := ⟨f y,by rintro rfl; exact (U₀).map_zero⟩
  have d : U₀ y = y+y ↔ y = 0 := ⟨g y,by rintro rfl; simp⟩
  rw [map_sub] at r
  rcases b with _|(_|_) <;> rcases c with _|(_|_) <;>
    simp [test,letter,twice_apply,ne_eq,r,a,d]

omit [Module ℚ (V (Copies n) u hu)] in
theorem projects_test (dis : Disjoint s t) {b} {x : W} (h : test b X₀ x) :
    ∃ i, test b (letter n u hu (colour s t i)) (B i x) := by
  have e := triple_component n u hu dis
  cases b with
  | some k =>
    obtain ⟨i,hi⟩ := not_forall.mp (mt (separate u hu x) (show x ≠ 0 from by cases k <;> exact h.1))
    refine ⟨i,?_⟩
    cases k
    · exact ⟨hi,(e _ _).symm.trans (congrArg (B i) h.2)⟩
    exact ⟨hi,(e _ _).symm.trans ((congrArg (B i) h.2).trans (map_add _ _ _))⟩
  | none =>
    by_contra! a
    apply h
    apply ext_broadcast u hu
    intro i
    rw [e,map_add,map_sub,e]
    exact not_not.mp (a i)

#print axioms test_map
#print axioms nonzero_broadcast
#print axioms detect
#print axioms projects_test

end Graviterra.Gaussian.Cycle
end
