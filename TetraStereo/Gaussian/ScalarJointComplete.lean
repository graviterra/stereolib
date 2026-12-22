import TetraStereo.Gaussian.ScalarJointDiagram
import TetraStereo.Gaussian.HatRankMetric
import TetraStereo.Gaussian.HatTable

/-!
# Graviterra — no missing predicate in the completed exchange

Completeness of the arithmetic rank metric turns the finite term
isometry into a total correspondence on the least closed diagram
with both graphs. Existence as literal arithmetic subspaces matters.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function Filter ScalarTerms ScalarPairs ScalarTable Hat
open scoped Topology
attribute [local instance] Hat.rankMetric

variable {S : Hat.System} {D : Old (Space S)} {F : Bool → Space S → Space S}
  {I : Type} [Fintype I] {X : Set (I → Space S)} (h : Facts (ambient S) D F)

include h

theorem partner (hx : Full (ambient S) D F X) :
    ∃! P : Pair (Space S) I, Limits (ambient S) D F P ∧ P false = X := by
  have near (n : ℕ) : ∃ P, term D F P ∧ ScalarTable.dist (ranked S) X (P false) < tol n := by
    obtain ⟨_,⟨P,hp,rfl⟩,e⟩ := hx.2 _ (tol_pos n)
    exact ⟨P,hp,e⟩
  choose P hp d using near
  let Y : ℕ → Object S I := fun n => ⟨P n true,present h (hp n) true⟩
  have cauchy : CauchySeq Y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tol_zero.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,?_⟩
    intro m hm n hn
    change ScalarTable.dist (ranked S) (P m true) (P n true) < ε
    rw [term_distance (ranks S) h true false (hp m) (hp n)]
    apply (triangle (ranks S) (present h (hp m) false) hx.1 (present h (hp n) false)).trans_lt
    rw [dist_symm]
    linarith only [(d m).trans (hN m hm),(d n).trans (hN n hn)]
  letI := rank_complete S I
  obtain ⟨Z,hz⟩ := cauchySeq_tendsto_of_complete cauchy
  let R : Pair (Space S) I := fun b => if b then Z.val else X
  have hr : Limits (ambient S) D F R := by
    refine ⟨?_,?_⟩
    · rintro (_|_)
      · exact hx.1
      exact Z.property
    intro ε hε
    obtain ⟨i,hi,hi'⟩ := ((tol_zero.eventually (gt_mem_nhds hε)).and
      ((Metric.tendsto_nhds.mp hz) ε hε)).exists
    refine ⟨P i,hp i,?_⟩
    rintro (_|_)
    · exact (d i).trans hi
    rw [dist_symm]
    exact hi'
  refine ⟨R,⟨hr,rfl⟩,?_⟩
  exact fun Q hq => hq.1.unique (ranks S) h hr false hq.2

theorem full_iff : Full (ambient S) D F X ↔
    ∃ P : Pair (Space S) I, Limits (ambient S) D F P ∧ P false = X := by
  constructor
  · exact fun hx => (partner h hx).exists
  rintro ⟨P,hp,rfl⟩
  exact hp.full false

#print axioms partner
#print axioms full_iff

end Graviterra.ScalarJoint
end
