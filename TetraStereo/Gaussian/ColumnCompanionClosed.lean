import TetraStereo.Gaussian.ColumnCompanionFinite
import TetraStereo.Gaussian.HatTable
import TetraStereo.Gaussian.HatRankMetric

/-!
# Graviterra — adjoining a finite scalar extension preserves rank closure

Regular expansions of an approximating sequence are Cauchy because
the distance scales by the degree. Their limit is old. Pulling back
along the fixed arithmetic column recovers the original limit, so one
finite construction still suffices over the closed old diagram.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function Filter ScalarTerms ScalarTable Hat ColumnInvariant
open scoped Topology
attribute [local instance] Hat.rankMetric

variable {S : Hat.System} [Module ℚ (Space S)] {I E : Type} [Fintype I] [Field E]
  {D : Old (Space S)} {f : E →+* AddMonoid.End (Space S)}
  {B : Subfield E} {K : Subalgebra B E} {b : Module.Basis I B K}
  (C : Context (ambient S) D f (entries b))
  (cl : ScalarGenerated.Closed (ambient S) D)
  (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (arith : ∀ z : K, (ambient S).alg.has (ScalarTerms.graph (f z.val)))

include C cl name arith

theorem finite_closed : ScalarGenerated.Closed (ambient S) (finite D f K) := by
  intro J _ A ha near
  let d := (Fintype.card I : ℝ)
  have pos : 0 < d := C.degree
  have approx (n : ℕ) : ∃ P Q, Match (ambient S) D f (entries b) (J := J) P Q ∧
      ScalarTable.dist (ranked S) A P < tol n ∧
      d * ScalarTable.dist (ranked S) A P < tol n := by
    obtain ⟨P,hp,err⟩ := near _
      (lt_min (tol_pos n) (div_pos (tol_pos n) pos))
    obtain ⟨Q,m,_⟩ := (finite_iff C name arith).mp hp
    exact ⟨P,Q,m,(lt_min_iff.mp err).1,(lt_div_iff₀' pos).mp (lt_min_iff.mp err).2⟩
  choose P Q m close scaled using approx
  let U : ℕ → Object S (I × J) := fun n => ⟨Q n,C.inside (m n).large⟩
  have cauchy : CauchySeq U := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tol_zero.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,?_⟩
    intro i hi j hj
    change ScalarTable.dist (ranked S) (Q i) (Q j) < ε
    rw [← (m i).metric C (m j)]
    apply (mul_le_mul_of_nonneg_left
      (triangle (ranks S) (m i).small ha (m j).small) pos.le).trans_lt
    rw [mul_add,dist_symm (ranked S) (P i) A]
    exact (add_lt_add ((scaled i).trans (hN i hi)) ((scaled j).trans (hN j hj))).trans_eq
      (add_halves ε)
  letI := rank_complete S (I × J)
  obtain ⟨Z,hz⟩ := cauchySeq_tendsto_of_complete cauchy
  have old : D.has Z.val := by
    apply cl Z.property
    intro ε hε
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hz ε hε).exists
    exact ⟨_,(m n).large,by rw [dist_symm]; exact hn⟩
  have pre := pre_has (col_graph C.graph) (C.inside old)
  have eq : A = col f (entries b) ⁻¹' Z.val := by
    apply dist_zero (ranks S) ha pre
    by_contra! ne
    obtain ⟨n,hn,hn'⟩ := ((tol_zero.eventually (gt_mem_nhds (half_pos ne))).and
      ((Metric.tendsto_nhds.mp hz) _ (half_pos ne))).exists
    have h := pre_dist (ranks S) (col_graph C.graph) (C.inside (m n).large) (C.inside old)
    rw [← (m n).recover C] at h
    exact (triangle (ranks S) ha (m n).small pre).not_gt
      ((add_lt_add ((close n).trans hn) (h.trans_lt hn')).trans_eq (add_halves _))
  rw [eq]
  exact preimage_old b old

#print axioms finite_closed

end Graviterra.ColumnCompanion
end
