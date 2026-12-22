import TetraStereo.Gaussian.ColumnIntegralCommon
import TetraStereo.Gaussian.ScalarRaw

/-!
# Graviterra — one finite witness for the common coefficient field

A strict inequality for a single finite rational binary construction
detects membership. The readings concern only length two and only finite
tests. Neither the scalar graph nor the nearest old label needs a reading.
-/

noncomputable section
namespace Graviterra.ColumnIntegral

open Set Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory Reconstruction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Family Ω}
  {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)} {X : Space S →+ Space S}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)}

theorem of_raw (R : Reconstruction.Raw S) (read : ∀ P : Set (Index n Unit → Space S),
    R.finite.has P → ∃ Q, Reads μ F X P Q) : Compatible μ F R.completed X n :=
  of_approximated (A := R.finite) (fun _ h => ScalarClosed.into (ranks S) R.inc h)
    (fun _ h => h.2) read

variable (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (simple : ∀ᵐ ω ∂μ, SimpleAt (F.old ω) (F.op ω) B c)
include hc simple

theorem Compatible.coefficient (hd : InAmbient (ambient S) D)
    (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
    (keep : Preserves D (f c)) (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
    (a : Compatible μ F D (f c) 1) : c ∈ coefficients f D ↔ c ∈ B := by
  rw [coefficient_graph f hd l cl]
  refine ⟨?_,fun h => named ⟨c,h⟩⟩
  intro h
  by_contra bad
  have e := (a.distance hd cl l hc keep named simple).2 ⟨_,h,ScalarTable.dist_self _ _⟩
  rw [if_neg bad] at e
  exact zero_lt_one.not_ge e

theorem finite_witness (R : Reconstruction.Raw S) (keep : Preserves R.completed (f c))
    (named : ∀ a : B, R.completed.has (ScalarTerms.graph (f a.val)))
    (read : ∀ P : Set (Index 1 Unit → Space S), R.finite.has P → ∃ Q, Reads μ F (f c) P Q) :
    c ∈ B ↔ ∃ P : Set (Bool → Space S), R.finite.has P ∧
      rank P < 2 * rank (P ∩ ScalarTerms.graph (f c)) := by
  have eq (P : Set (Bool → Space S)) :
      rank P < 2 * rank (P ∩ ScalarTerms.graph (f c)) ↔
        ScalarTable.dist (ranked S) P (ScalarTerms.graph (f c)) < 1 := by
    rw [ScalarTable.dist,graph_rank (ranks S) hc]
    change rank P < 2 * rank (P ∩ ScalarTerms.graph (f c)) ↔
      rank P + 1 - 2 * rank (P ∩ ScalarTerms.graph (f c)) < 1
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    have old : R.completed.has (ScalarTerms.graph (f c)) := named ⟨c,h⟩
    obtain ⟨P,hp,d⟩ := old.2 _ zero_lt_one
    rw [ScalarTable.dist_symm] at d
    exact ⟨P,hp,(eq P).mpr d⟩
  rintro ⟨P,hp,d⟩
  by_contra bad
  have h := (of_raw R read).distance R.inside R.closed R.linear hc keep named simple
  have e := h.2 ⟨P,ScalarClosed.into (ranks S) R.inc hp,rfl⟩
  rw [if_neg bad] at e
  exact e.not_gt ((eq P).mp d)

#print axioms of_raw
#print axioms Compatible.coefficient
#print axioms finite_witness

end Graviterra.ColumnIntegral
end
