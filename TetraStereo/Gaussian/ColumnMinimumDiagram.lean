import TetraStereo.Gaussian.ColumnMinimumTransport
import TetraStereo.Gaussian.HatTable
import TetraStereo.Gaussian.ScalarMatrixRules

/-!
# Graviterra — invariant minimization on the actual closed old diagram

The weighted minimum is attained on an old relation stable under every
old graph map preserving the targets. Rational linearity supplies sums.
Rank closure of the old diagram supplies literal meets and limits.
Transport uses graph images, inverse images and the arithmetic
rank-nullity identity. No structural assumption about invariant relations
is made.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Hat ScalarTerms
variable {S : Hat.System} {D : Old (Space S)} {T X : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem commute (h : ScalarTable.Preserves D X) (ht : D.has (ScalarTerms.graph T))
    (x : Space S) : T (X x) = X (T x) :=
  h ht (ScalarLift.pair x (T x)) rfl

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (lin : WithLinear D ℚ)

def arity (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (lin : WithLinear D ℚ) (I : Type) [Fintype I] : Arity S I where
  has := D.has
  named h := hd h
  full := D.full
  inf := D.cap
  sup := ScalarMatrixRules.sum lin
  closed h a := cl h a

theorem transport (ht : D.has (ScalarTerms.graph T)) :
    Transport (arity hd cl lin I) (ScalarTable.act T I) where
  push h := ScalarMatrixRules.map_image (ScalarTable.act_has ht) h
  pull h := ScalarMatrixRules.map_preimage (ScalarTable.act_has ht) h
  image h := ScalarMatrixRules.map_image (ScalarTable.act_has (hd ht)) h
  preimage h := ScalarMatrixRules.map_preimage (ScalarTable.act_has (hd ht)) h
  nullity h := ScalarTable.nullity (Hat.ranks S) (ScalarTable.act_has (hd ht)) h

include hd cl lin

theorem weighted (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S))
    (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, (ambient S).alg.has (W j)) :
    ∃ P, D.has P ∧ (∀ Q, D.has Q → value u b W P ≤ value u b W Q) ∧
      (∀ Q, D.has Q → value u b W Q ≤ value u b W P → Q ⊆ P) ∧
      ∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) →
        (∀ j, ∀ v ∈ W j, T ∘ v ∈ W j) → ∀ v ∈ P, T ∘ v ∈ P := by
  obtain ⟨P,hp,m,g,k⟩ := invariant (arity hd cl lin I) u b W hb hw
  refine ⟨P,hp,m,g,?_⟩
  intro T h t v hv
  exact k _ (transport hd cl lin h) (fun j _ a => t j _ a) hv

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.commute
#print axioms Graviterra.ColumnMinimum.arity
#print axioms Graviterra.ColumnMinimum.transport
#print axioms Graviterra.ColumnMinimum.weighted
