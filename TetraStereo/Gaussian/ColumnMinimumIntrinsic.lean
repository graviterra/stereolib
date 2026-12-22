import TetraStereo.Gaussian.ColumnMinimumIsomorphism
import TetraStereo.Gaussian.ColumnMinimumCoefficients
import TetraStereo.Gaussian.ColumnMinimumWitness
import TetraStereo.Gaussian.ColumnInvariantVisible

/-!
# Graviterra — the intrinsic coefficient field in the minimum theorem

Here the small field is the one cut out by the old commutant. The
remaining local assumptions are simplicity and coverage of the central
old operators by the given field action. Neither is postulated for the
global seven-reading diagram.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat ScalarTerms ColumnInvariant
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {I J E : Type} [Fintype I] [Fintype J] [Field E]
  {f : E →+* AddMonoid.End (Space S)} {c : E}

section
variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (hs : Simple D) (cov : Covered D f)
  (keep : ∀ a : E, ScalarTable.Preserves D (f a))

include hd cl lin hs cov keep

omit [Fintype J] in
theorem intrinsic_iso :
    ∃ e : Fixed D I ≃o Submodule (Reconstruction.coefficients f D)
      (I → Reconstruction.coefficients f D), ∀ P : Fixed D I, rank P.val =
        (Module.finrank (Reconstruction.coefficients f D) (e P) : ℝ) := by
  let B := Reconstruction.coefficients f D
  have old (a : B) : D.has (ScalarTerms.graph (f a.val)) :=
    (Reconstruction.coefficient_graph f hd lin cl a.val).mp a.property
  exact ⟨invariant_iso hd cl lin hs (cov.center hd cl lin) old (fun a => keep a.val) I,
    invariant_iso_rank hd cl lin hs (cov.center hd cl lin) old (fun a => keep a.val)⟩

theorem intrinsic_minimum (u : ℝ) (b : J → ℝ) (W : J → Submodule E (I → E))
    (hb : ∀ j, 0 ≤ b j) (graphs : ∀ a, (ambient S).alg.has (ScalarTerms.graph (f a))) :
    ∃ Y, Winner D f (Reconstruction.coefficients f D) u b W Y :=
  coefficients u b W hd cl lin hs (cov.center hd cl lin)
    (fun a => (Reconstruction.coefficient_graph f hd lin cl a.val).mp a.property)
    hb graphs keep

end

omit [Fintype I] [Fintype J] in
theorem intrinsic_witness {L : ScalarSyntax.ListOf (Space S)}
    (A : ScalarGenerated.Source (ambient S) L)
    (hs : Simple (ScalarGenerated.complete A))
    (cov : Covered (ScalarGenerated.complete A) f)
    (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
    (keep : ∀ i, ∀ x ∈ L.pred i, f c ∘ x ∈ L.pred i) :
    c ∈ Reconstruction.coefficients f (ScalarGenerated.complete A) ↔
      ∃ n : ℕ, ∃ P ∈ ScalarSyntax.levels (ScalarGenerated.expanded L) n Bool,
        rank P < 2 * rank (P ∩ ScalarTerms.graph (f c)) := by
  have hd : InAmbient (ambient S) (ScalarGenerated.complete A) := ScalarGenerated.incl A
  have lin := ScalarGenerated.lin A
  have cl : ScalarGenerated.Closed (ambient S) (ScalarGenerated.complete A) :=
    fun h a => ScalarGenerated.closed A h a
  exact field_level_witness A hs (cov.center hd cl lin) hc keep
    (fun a => (Reconstruction.coefficient_graph f hd lin cl a.val).mp a.property)

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.intrinsic_iso
#print axioms Graviterra.ColumnMinimum.intrinsic_minimum
#print axioms Graviterra.ColumnMinimum.intrinsic_witness
