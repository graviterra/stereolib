import TetraStereo.Gaussian.ColumnInvariantClassification
import TetraStereo.Gaussian.ScalarCoefficients

/-!
# Graviterra — the intrinsic coefficient field on a simple piece

The field of old coefficients need not be supplied separately. If
every old central operator comes from the ambient field action then
its coefficient already lies in the field recovered by old graph
membership. This is conditional on that centralizer statement.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function ScalarTerms Hat Reconstruction
variable {S : Hat.System} [Module ℚ (Space S)] {E : Type} [Field E]
  {D : Old (Space S)} {f : E →+* AddMonoid.End (Space S)}

def Covered (D : Old (Space S)) (f : E →+* AddMonoid.End (Space S)) : Prop :=
  ∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) →
    (∀ U : Space S →+ Space S, D.has (ScalarTerms.graph U) → Function.Commute T U) →
    ∃ a : E, T = f a

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ)

include hd cl lin

theorem Covered.center (h : Covered D f) : Center D f (coefficients f D) := by
  intro T named central
  obtain ⟨a,rfl⟩ := h T named central
  exact ⟨⟨a,(coefficient_graph f hd lin cl a).mpr named⟩,rfl⟩

theorem visible_classification (hs : Simple D) (cen : Covered D f)
    (keep : ∀ a : E, ScalarTable.Preserves D (f a))
    {I : Type} [Fintype I] {P : Set (I → Space S)} :
    D.has P ∧ Invariant D P ↔
      ∃ s, Free P s ∧ Rows (f.comp (coefficients f D).subtype) P s :=
  classification lin hd hs (cen.center hd cl lin)
    (fun a => (coefficient_graph f hd lin cl _).mp a.property) (fun a => keep a.val)

#print axioms Covered.center
#print axioms visible_classification

end Graviterra.ColumnInvariant
end
