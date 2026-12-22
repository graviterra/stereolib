import TetraStereo.Gaussian.ColumnIntegralRaw
import TetraStereo.Gaussian.ColumnCompanionInheritance

/-!
# Graviterra — ordinary actions integrated from a common field on the pieces

The pieces may supply their own ordinary actions. The compatibility
hypothesis is restricted to width one, before rank closure. The hypothesis
that the pieces have the same field is separate from the two rank identities.
No decomposition into such pieces is asserted.
-/

noncomputable section
namespace Graviterra.ColumnIntegral

open Set Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory Reconstruction ColumnCompanion

variable {E : Type} [Field E] {B : Subfield E} {c : E}
  {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {f : E →+* AddMonoid.End (Space S)}

theorem of_piece (p : Piece D f) (c : E) : SimpleAt D (f c) (coefficients f D) c :=
  ⟨p.inside,p.closed,⟨inferInstance,p.rational⟩,p.arithmetic c,p.keep c,p.unary,
    f,rfl,p.control,p.constants⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Family Ω}
  [∀ ω, Module ℚ (Space (F.system ω))]

theorem from_pieces (R : Reconstruction.Raw S) (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
    (keep : Preserves R.completed (f c))
    (named : ∀ a : B, R.completed.has (ScalarTerms.graph (f a.val)))
    (pieces : ∀ᵐ ω ∂μ, ∃ g : E →+* AddMonoid.End (Space (F.system ω)),
      F.op ω = g c ∧ Piece (F.old ω) g ∧ coefficients g (F.old ω) = B)
    (read : ∀ (n : ℕ) (P : Set (Index n Unit → Space S)),
      R.finite.has P → ∃ Q, Reads μ F (f c) P Q) :
    (∀ n, Density R.completed (f c) n ↔
      LinearIndependent B (fun i : Fin (n+1) => c ^ i.val)) ∧
    (Avoids R.completed (f c) ↔ Transcendental B c) ∧
    (∀ n, potential R.completed (f c) n = contribution B c n) ∧
    (c ∈ B ↔ ∃ P : Set (Bool → Space S), R.finite.has P ∧
      rank P < 2 * rank (P ∩ ScalarTerms.graph (f c))) := by
  have h : ∀ᵐ ω ∂μ, SimpleAt (F.old ω) (F.op ω) B c := by
    filter_upwards [pieces] with ω hω
    obtain ⟨g,e,p,q⟩ := hω
    rw [e,← q]
    exact of_piece p c
  have a (n) := of_raw R (read n)
  exact ⟨fun n => (a n).common R.inside R.closed R.linear hc keep named h,
    common_avoidance R.inside R.closed R.linear hc keep named h a,
    common_potential R.inside R.closed R.linear hc keep named h a,
    finite_witness hc h R keep named (read 1)⟩

#print axioms of_piece
#print axioms from_pieces

end Graviterra.ColumnIntegral
end
