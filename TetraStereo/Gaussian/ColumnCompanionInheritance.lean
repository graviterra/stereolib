import TetraStereo.Gaussian.ColumnCompanion
import TetraStereo.Gaussian.ColumnCompanionRigidity

/-!
# Graviterra — finite extension and recovery of the coefficient field

These results concern any piece with the stated unary dichotomy and
centralizer property. Adjoining a finite extension preserves all the
hypotheses on that piece. The old-graph test on the enlarged diagram
recovers exactly the extension. The process can therefore be iterated.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Function ScalarTerms Hat ColumnInvariant Reconstruction

variable {S : Hat.System} [Module ℚ (Space S)] {I J E : Type} [Fintype I] [Fintype J] [Field E]
  {D : Old (Space S)} {f : E →+* AddMonoid.End (Space S)}

structure Piece (D : Old (Space S)) (f : E →+* AddMonoid.End (Space S)) : Prop where
  inside : InAmbient (ambient S) D
  closed : ScalarGenerated.Closed (ambient S) D
  rational : WithLinear D ℚ
  unary : Simple D
  center : Covered D f
  arithmetic : ∀ z : E, (ambient S).alg.has (ScalarTerms.graph (f z))
  keep : ∀ z : E, ScalarTable.Preserves D (f z)

namespace Piece
variable (P : Piece D f) {K L : Subalgebra (coefficients f D) E}
  (b : Module.Basis I (coefficients f D) K) (c : Module.Basis J (coefficients f D) L)
include P

theorem constants (a : coefficients f D) : D.has (ScalarTerms.graph (f a.val)) :=
  (coefficient_graph f P.inside P.rational P.closed _).mp a.property

theorem control : Center D f (coefficients f D) :=
  P.center.center P.inside P.closed P.rational

include b

theorem basis : Context (ambient S) D f (entries b) :=
  basis_context P.inside P.closed P.rational P.unary P.arithmetic P.keep P.control b

theorem extension :
    Piece (finite D f K) f ∧ (↑(coefficients f (finite D f K)) : Set E) = (K : Set E) := by
  have C := P.basis b
  have hg : ∀ z : K, (ambient S).alg.has (ScalarTerms.graph (f z.val)) :=
    fun z => P.arithmetic z.val
  have hi : InAmbient (ambient S) (finite D f K) :=
    fun {_} [_] {_} h => finite_inside C P.constants hg h
  have hc : ScalarGenerated.Closed (ambient S) (finite D f K) :=
    fun {_} [_] {_} h a => finite_closed C P.closed P.constants hg h a
  have hl := finite_linear (f := f) (K := K) P.rational
  have hs := simple C P.unary P.control P.constants hg
  have covered : Covered (finite D f K) f := by
    intro T ht hT
    obtain ⟨z,hz⟩ := (center_iff C P.unary P.control P.constants P.arithmetic P.keep T).mp
      ⟨ht,graph_invariant.mpr hT⟩
    exact ⟨z.val,hz⟩
  refine ⟨⟨hi,hc,hl,hs,covered,P.arithmetic,fun z => preserves C P.constants hg (P.keep z)⟩,?_⟩
  letI := ranked_nontrivial (ranks S)
  ext z
  exact (coefficient_graph f hi hl hc z).trans
    (visible_iff C P.unary P.control P.constants hg P.keep z)

include c

theorem order : Included (finite D f K) (finite D f L) ↔ K ≤ L :=
  inclusion (P.basis b) P.unary P.control P.constants P.arithmetic P.keep (P.basis c)

theorem equal :
    (Included (finite D f K) (finite D f L) ∧ Included (finite D f L) (finite D f K)) ↔
      K = L :=
  recovered (P.basis b) P.unary P.control P.constants P.arithmetic P.keep (P.basis c)

#print axioms constants
#print axioms control
#print axioms basis
#print axioms extension
#print axioms order
#print axioms equal

end Piece
end Graviterra.ColumnCompanion
end
