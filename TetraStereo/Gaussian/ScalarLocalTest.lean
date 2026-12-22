import TetraStereo.Gaussian.ScalarQuotientTest
import TetraStereo.Gaussian.ScalarReconstruction
import TetraStereo.Gaussian.ScalarReach

/-!
# Graviterra — predicting an operator from one tuple modulo an old predicate

At a nonzero class v mod Z, consider all old endomorphisms that send v
into Z. They also send Xv into Z precisely when there is an old linear
relation that predicts Xv from v, with uniqueness modulo Z. This detects
exactly the failure of avoidance.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} [Module ℚ (Space S)] {J : Type} [Fintype J]
  {D : Old (Space S)} {v : J → Space S} {Z : Set (J → Space S)}
  {X : Space S →+ Space S}

def Predicts (D : Old (Space S)) (Z : Set (J → Space S)) (v : J → Space S)
    (X : Space S →+ Space S) : Prop :=
  ∀ T : Module.End ℚ (Space S), EndPreserves D T → T ∘ v ∈ Z → T ∘ (X ∘ v) ∈ Z

omit [Fintype J] in
theorem of_old_relation {I : Type} [Fintype I] {P : Set (I → Space S)}
    (hp : D.has P) (i o : J → I)
    (det : ∀ x ∈ P, select i x ∈ Z → select o x ∈ Z)
    {x : I → Space S} (hx : x ∈ P) (he : select o x = X ∘ select i x) :
    Predicts D Z (select i x) X := by
  intro T ht h
  rw [← he]
  exact det _ (ht hp x hx) h

def relation (D : Old (Space S)) (v : J → Space S) (X : Space S →+ Space S) :=
  {w | ∃ T : Module.End ℚ (Space S), EndPreserves D T ∧
    T ∘ Sum.elim v (X ∘ v) = w}

omit [Fintype J] in
theorem Predicts.deterministic (h : Predicts D Z v X) :
    restrictInput (relation D v X) Sum.inl Z ⊆ restrictInput (relation D v X) Sum.inr Z := by
  rintro w ⟨⟨T,ht,rfl⟩,hv⟩
  exact ⟨⟨T,ht,rfl⟩,h _ ht hv⟩

variable (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D)
include hd l cl

theorem relation_old (v : J → Space S) (X : Space S →+ Space S) :
    D.has (relation D v X) :=
  Reconstruction.orbit hd cl l _

theorem vanishes (hz : D.has Z) (a : Avoids D X) (h : Predicts D Z v X) : v ∈ Z := by
  refine a (relation_old hd l cl v X) hz Sum.inl Sum.inr ?_
    (Sum.elim v (X ∘ v)) ⟨LinearMap.id,?_,rfl⟩ rfl
  · exact fun _ hw hi => (h.deterministic ⟨hw,hi⟩).2
  exact fun {_} [_] {_} _ _ hv => hv

theorem criterion : Avoids D X ↔
    ∀ {L : Type} [Fintype L] {P : Set (L → Space S)}, D.has P →
      ∀ w, Predicts D P w X → w ∈ P := by
  refine ⟨fun a {_} [_] {_} hp _ => vanishes hd l cl hp a,?_⟩
  intro h I J _ _ P Z hp hz i o det v hv he
  exact h hz _ (of_old_relation hp i o det hv he)

#print axioms of_old_relation
#print axioms Predicts.deterministic
#print axioms relation_old
#print axioms vanishes
#print axioms criterion

end Graviterra.ScalarLocal
end
