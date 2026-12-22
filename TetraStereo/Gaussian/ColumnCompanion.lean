import TetraStereo.Gaussian.ColumnCompanionWeighted
import TetraStereo.Gaussian.ColumnCompanionMatrix
import TetraStereo.Gaussian.ColumnCompanionClosed
import TetraStereo.Gaussian.ColumnInvariantVisible

/-!
# Graviterra — the arithmetic finite-extension theorem on a simple piece

The hypotheses are the unary invariant-label dichotomy and a bound on
the old center, together with a closed rational old diagram and the
ordinary field action. Every finite extension inside the action then
obeys regular substitution in all arities. The generated diagram over
the extension is already rank-closed, with a single old predicate on
the basis column as a normal form.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms Hat ColumnInvariant Reconstruction
variable {S : Hat.System} [Module ℚ (Space S)] {I E : Type} [Fintype I] [Field E]
  {D : Old (Space S)} {f : E →+* AddMonoid.End (Space S)}
  {B : Subfield E} {K : Subalgebra B E}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (hs : Simple D)
  (hg : ∀ z : E, (ambient S).alg.has (ScalarTerms.graph (f z)))
  (keep : ∀ z : E, ScalarTable.Preserves D (f z))

include hd cl lin hs hg keep

theorem basis_context (cen : Center D f B) (b : Module.Basis I B K) :
    Context (ambient S) D f (entries b) := by
  letI := b.index_nonempty
  exact context hd cl lin hs cen (fun i => hg (entries b i))
    (fun i => keep (entries b i)) (independent b)

theorem finite_extension (cen : Center D f B)
    (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val))) (b : Module.Basis I B K) :
    ScalarGenerated.Closed (ambient S) (finite D f K) ∧
    (∀ {L : Type} [Fintype L] (t : Term D K L),
      rank (Term.actual (K := K) f t) = rank (Term.expanded f b t) / Fintype.card I) ∧
    (∀ {L : Type} [Fintype L] {P : Set (L → Space S)},
      (finite D f K).has P ↔ ∃ Q, D.has Q ∧ P = col f (entries b) ⁻¹' Q) := by
  have C := basis_context hd cl lin hs hg keep cen b
  have arith : ∀ z : K, (ambient S).alg.has (ScalarTerms.graph (f z.val)) := fun z => hg _
  exact ⟨finite_closed C cl name arith,fun {_} [_] t => t.rank_law C name arith,
    fun {_} [_] {_} => normal_form C name arith⟩

theorem intrinsic (cen : Covered D f)
    {F : Subalgebra (coefficients f D) E} (b : Module.Basis I (coefficients f D) F) :
    ScalarGenerated.Closed (ambient S) (finite D f F) ∧
    (∀ {L : Type} [Fintype L] (t : Term D F L),
      rank (Term.actual (K := F) f t) = rank (Term.expanded f b t) / Fintype.card I) ∧
    (∀ {L : Type} [Fintype L] {P : Set (L → Space S)},
      (finite D f F).has P ↔ ∃ Q, D.has Q ∧ P = col f (entries b) ⁻¹' Q) :=
  finite_extension hd cl lin hs hg keep (cen.center hd cl lin)
    (fun a => (coefficient_graph f hd lin cl _).mp a.property) b

#print axioms basis_context
#print axioms finite_extension
#print axioms intrinsic

end Graviterra.ColumnCompanion
end
