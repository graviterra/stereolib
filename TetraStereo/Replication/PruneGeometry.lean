import TetraStereo.Replication.PruneSigns
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
Graviterra. Dimension-sensitive upper bounds for fixed labels. The
retained set consists entirely of the original auxiliary points.
-/
noncomputable section
namespace Replication.Prune
open Finset Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Keep precisely the membership answers about the designated labels. -/
def preserves (P Q S R : Finset E) : Prop :=
  ∀ T ⊆ (P : Set E), ∀ x ∈ R,
    (x ∈ convexHull ℝ (T ∪ (S : Set E)) ↔ x ∈ convexHull ℝ (T ∪ (Q : Set E)))

def atRoot (x p : E) : (Module.Dual ℝ E) →ₗ[ℝ] ℝ where
  toFun f := f (p - x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atLabel (p : E) : (Module.Dual ℝ E × ℝ) →ₗ[ℝ] ℝ where
  toFun b := b.1 p + b.2
  map_add' b c := by
    change b.1 p + c.1 p + (b.2+c.2) = b.1 p + b.2 + (c.1 p + c.2)
    ring
  map_smul' t b := by
    change t*b.1 p + t*b.2 = t*(b.1 p + b.2)
    ring

omit [FiniteDimensional ℝ E] in
private theorem transfer {P R Q S : Finset E} (sub : S ⊆ Q)
    (h : ∀ T ⊆ (P : Set E), ∀ x ∈ R, x ∉ convexHull ℝ (T ∪ (S : Set E)) →
      ∃ g : Module.Dual ℝ E, ∀ p ∈ T ∪ (Q : Set E), g x < g p) :
    preserves P Q S R := by
  intro T ht x hx
  constructor
  · exact fun hh => convexHull_mono (Set.union_subset_union_right T (coe_subset.mpr sub)) hh
  intro hq
  by_contra hn
  obtain ⟨g,hg⟩ := h T ht x hx hn
  have sub' : T ∪ (Q : Set E) ⊆ {p | g x < g p} := hg
  have bad : g x < g x := convexHull_min sub' (convex_halfSpace_gt g.isLinear (g x)) hq
  exact lt_irrefl _ bad

/-- All questions about a single specified point, even an external one. -/
theorem one_root (P Q : Finset E) (x : E) :
    ∃ S ⊆ Q, S.card ≤ budget P.card (finrank ℝ E) ∧ preserves P Q S {x} := by
  classical
  let L : P → Module.Dual ℝ E →ₗ[ℝ] ℝ := fun i => atRoot x i.val
  obtain ⟨S,sub,card,sign⟩ := sign_subfamily L (atRoot x) Q
  refine ⟨S,sub,by simpa using card,transfer sub ?_⟩
  intro T ht z hz hn
  rw [mem_singleton.mp hz] at hn ⊢
  have ft := (P.finite_toSet.subset ht).union S.finite_toSet
  obtain ⟨f,t,hx,hp⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ft.isClosed_convexHull hn
  have pos (p : E) (he : p ∈ T ∪ (S : Set E)) : 0 < atRoot x p f.toLinearMap := by
    change 0 < f (p-x)
    rw [map_sub]
    exact sub_pos.mpr (hx.trans (hp p (subset_convexHull ℝ _ he)))
  obtain ⟨g,hg,ga⟩ := sign f.toLinearMap (fun p he => pos p (Or.inr he))
  refine ⟨g,?_⟩
  intro p he
  have high : 0 < atRoot x p g := by
    rcases he with h | h
    · exact (hg ⟨p,ht h⟩).1 (pos p (Or.inl h))
    exact ga p h
  change 0 < g (p-x) at high
  rwa [map_sub,sub_pos] at high

/-- The affine chart costs one more dimension and answers every target. -/
theorem all_roots (P Q : Finset E) :
    ∃ S ⊆ Q, S.card ≤ budget P.card (finrank ℝ E + 1) ∧ preserves P Q S P := by
  classical
  let L : P → (Module.Dual ℝ E × ℝ) →ₗ[ℝ] ℝ := fun i => atLabel i.val
  obtain ⟨S,sub,card,sign⟩ := sign_subfamily L atLabel Q
  refine ⟨S,sub,by simpa using card,transfer sub ?_⟩
  intro T ht x hx hn
  have ft := (P.finite_toSet.subset ht).union S.finite_toSet
  obtain ⟨f,t,hx',hp⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ft.isClosed_convexHull hn
  let b : Module.Dual ℝ E × ℝ := (f.toLinearMap,-t)
  have pos (p : E) (he : p ∈ T ∪ (S : Set E)) : 0 < atLabel p b := by
    change 0 < f p + -t
    exact sub_pos.mpr (hp p (subset_convexHull ℝ _ he))
  obtain ⟨c,hc,ha⟩ := sign b (fun p he => pos p (Or.inr he))
  have neg : atLabel x c < 0 := (hc ⟨x,hx⟩).2 (show f x + -t < 0 from sub_neg.mpr hx')
  refine ⟨c.1,?_⟩
  intro p he
  have high : 0 < atLabel p c := by
    rcases he with h | h
    · exact (hc ⟨p,ht h⟩).1 (pos p (Or.inl h))
    exact ha p h
  change c.1 x + c.2 < 0 at neg
  change 0 < c.1 p + c.2 at high
  linarith

/-- Uniform interpolation by the number of requested targets. -/
theorem many_roots (P Q R : Finset E) :
    ∃ S ⊆ Q, S.card ≤ R.card * budget P.card (finrank ℝ E) ∧ preserves P Q S R := by
  classical
  choose U sub cap one using one_root P Q
  have incl : R.biUnion U ⊆ Q := by
    intro p hp
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hp
    exact sub x h
  have hc : (R.biUnion U).card ≤ R.card * budget P.card (finrank ℝ E) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := R) (fun x _ => cap x)
  refine ⟨_,incl,hc,?_⟩
  intro T ht x hx
  constructor
  · exact fun hh => convexHull_mono (Set.union_subset_union_right T (coe_subset.mpr incl)) hh
  intro hh
  have mem := (one x T ht x (mem_singleton_self x)).mpr hh
  have us : U x ⊆ R.biUnion U := fun p hp => mem_biUnion.mpr ⟨x,hx,hp⟩
  exact convexHull_mono (Set.union_subset_union_right T (coe_subset.mpr us)) mem

#print axioms one_root
#print axioms all_roots
#print axioms many_roots

end Replication.Prune
