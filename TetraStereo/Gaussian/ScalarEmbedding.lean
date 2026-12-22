import TetraStereo.Gaussian.ScalarAvoidance

/-!
# Graviterra — an embedding into the hidden action forces the generic ranks

The intertwining function need not be assumed additive, surjective or
rank preserving. It is enough that it preserve and reflect membership in
the old predicates. The graph condition is on the candidate action itself.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Set Function ScalarTerms ScalarTable Hat
variable {S : Hat.System} {D : Old (Space S)} {X Y : Space S →+ Space S}

def Embeds (D : Old (Space S)) (X Y : Space S →+ Space S) : Prop :=
  ∃ g : Space S → Space S, (∀ x, g (X x) = Y (g x)) ∧
    ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, D.has P →
      ∀ v, v ∈ P ↔ g ∘ v ∈ P

theorem Embeds.keep (e : Embeds D X Y) (h : Preserves D Y) : Preserves D X := by
  obtain ⟨g,eq,fix⟩ := e
  intro I _ P hp v hv
  apply (fix hp _).mpr
  have he : g ∘ (X ∘ v) = Y ∘ (g ∘ v) := funext fun _ => eq _
  rw [he]
  exact h hp _ ((fix hp v).mp hv)

theorem Embeds.avoids (e : Embeds D X Y) (h : Avoids D Y) : Avoids D X := by
  obtain ⟨g,eq,fix⟩ := e
  intro I J _ _ P Z hp hz i o det v hv hX
  apply (fix hz _).mpr
  refine h hp hz i o det (g ∘ v) ((fix hp v).mp hv) ?_
  exact funext fun j => (congrArg g (congrFun hX j)).trans (eq _)

theorem Admissible.of_embedding (a : Admissible D Y)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (e : Embeds D X Y) :
    Admissible D X := ⟨hx,e.keep a.keep,e.avoids a.avoids⟩

variable {E : Type} {C : E → Space S →+ Space S} {q : ℕ → E} {U : ℕ → Space S →+ Space S}
  [Module ℚ (Space S)] (M : Setup (ambient S) D C q U) (l : WithLinear D ℚ)

include M l

theorem admissible : Admissible D (U 0) :=
  ⟨M.full.has (.inr 0),M.keepU 0,M.avoids l⟩

theorem of_embedding (cl : ScalarGenerated.Closed (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (e : Embeds D X (U 0)) :
    Agrees (ranked S) D (U 0) X :=
  agrees M.old cl (admissible M l) ((admissible M l).of_embedding hx e)

#print axioms Embeds.keep
#print axioms Embeds.avoids
#print axioms Admissible.of_embedding
#print axioms admissible
#print axioms of_embedding

end Graviterra.ScalarChain
end
