import TetraStereo.Gaussian.ScalarEmbedding
import TetraStereo.Gaussian.ScalarSingleOrbit
import TetraStereo.Gaussian.ScalarSingleUnary

/-!
# Graviterra — one-way implications suffice for the entire vector orbit

Compare an action X avoiding old quotient coincidences to an arbitrary
arithmetic operator Y. Every universal implication used here has just
two old predicates and one block of equations. Testing implication only
from X to Y suffices for full equivalence, with a completed isometry.
-/

noncomputable section
namespace Graviterra.ScalarChain

open Function Set Hat Gaussian ScalarTable ScalarTerms
variable {S : Hat.System} {D : Old (Space S)} {X Y : Space S →+ Space S}

def Includes (D : Old (Space S)) (X Y : Space S →+ Space S) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {P : Set (I → Space S)} {Z : Set (K → Space S)}, D.has P → D.has Z →
    ∀ (i o : J → I) (k : K → I),
    (∀ v ∈ P, select o v = X ∘ select i v → select k v ∈ Z) →
    ∀ v ∈ P, select o v = Y ∘ select i v → select k v ∈ Z

theorem Embeds.includes (e : Embeds D Y X) : Includes D X Y := by
  obtain ⟨g,eq,fix⟩ := e
  intro I J K _ _ _ P Z hp hz i o k h v hv hy
  apply (fix hz _).mpr
  apply h (g ∘ v) ((fix hp v).mp hv)
  exact funext fun j => (congrArg g (congrFun hy j)).trans (eq _)

theorem Includes.keep (incl : Includes D X Y) (hx : Preserves D X) : Preserves D Y := by
  intro I _ P hp v hv
  have hi := D.pull (Sum.inl : I → I ⊕ I) hp
  refine incl hi hp Sum.inl Sum.inr Sum.inr ?_ (Sum.elim v (Y ∘ v)) hv rfl
  intro w hw e
  rw [e]
  exact hx hp (select Sum.inl w) hw

theorem Includes.avoids (incl : Includes D X Y) (hx : Avoids D X) : Avoids D Y :=
  fun {_ _} [_] [_] {_ _} hp hz i o h => incl hp hz i o i (hx hp hz i o h)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D) (a : Admissible D X)
  (hy : (ambient S).alg.has (ScalarTerms.graph Y))

include hd l cl a hy

theorem same_iff_admissible : SameOldOrbit D X Y ↔ Admissible D Y := by
  constructor
  · intro e
    obtain ⟨g,hg,fix⟩ := e.symm
    exact a.of_embedding hy ⟨g,hg,fix⟩
  exact fun b => ScalarSingle.same_old_orbit hd l a.graph hy (agrees hd cl a b)

theorem same_iff_embedding : SameOldOrbit D X Y ↔ Embeds D Y X := by
  constructor
  · intro e
    obtain ⟨g,hg,fix⟩ := e.symm
    exact ⟨g,hg,fix⟩
  exact fun e => (same_iff_admissible hd l cl a hy).mpr (a.of_embedding hy e)

theorem same_iff_includes : SameOldOrbit D X Y ↔ Includes D X Y := by
  refine ⟨fun e => ((same_iff_embedding hd l cl a hy).mp e).includes,?_⟩
  intro i
  exact (same_iff_admissible hd l cl a hy).mpr ⟨hy,i.keep a.keep,i.avoids a.avoids⟩

theorem same_iff_scores : SameOldOrbit D X Y ↔ Agrees (ranked S) D X Y :=
  ⟨fun e => agrees hd cl a ((same_iff_admissible hd l cl a hy).mp e),
    ScalarSingle.same_old_orbit hd l a.graph hy⟩

theorem same_iff_unary : SameOldOrbit D X Y ↔ ScalarSingle.Unary (ranked S) D X Y :=
  (same_iff_scores hd l cl a hy).trans (ScalarSingle.agrees_iff_unary (ranks S) hd a.graph hy)

theorem same_iff_isometry : SameOldOrbit D X Y ↔ ∃ g, ScalarSingle.Motion D X Y g :=
  (same_iff_scores hd l cl a hy).trans (ScalarSingle.agrees_iff_motion hd l a.graph hy)

#print axioms Embeds.includes
#print axioms Includes.keep
#print axioms Includes.avoids
#print axioms same_iff_admissible
#print axioms same_iff_embedding
#print axioms same_iff_includes
#print axioms same_iff_scores
#print axioms same_iff_unary
#print axioms same_iff_isometry

end Graviterra.ScalarChain
end
