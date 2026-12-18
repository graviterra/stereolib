import TetraStereo.Combinatorics.UniversalMolClarStripRectangles

/-! # Recombination of all chain restrictions

There is a bijection between supported matchings and arbitrary
tuples of their local restrictions. Since local support is full on
each chain, the global support consists of every perfect matching
using only active bonds.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P : Perm I}
  {A : Finset (Perm I)} {c : Perm I → ℂ} {n : ℕ} {U : Fin n → Finset (Sites I)}
  {a : Chart E} {B : Finset Point} {S : Fin n → Finset (Face B)}

def projection (a : Chart E) (A : Finset (Perm I)) (S : Fin n → Finset (Face B)) (T : A)
    (i : Fin n) : ↥(traces a A (S i)) :=
  ⟨traceOn a (S i) T.val,mem_image_of_mem _ T.property⟩

variable (D : Active a A P U S)
include D

theorem Active.shrink (i) {T V Q : Perm I} (t : T ∈ A) (v : V ∈ A)
    (b : Splice (U i) T V Q) : Splice (sites a (S i)) T V Q := by
  intro r
  rw [b r]
  by_cases m : Sum.inr r ∈ sites a (S i)
  · rw [if_pos m,if_pos (D.inside i m)]
  rw [if_neg m]
  split
  · next h =>
    have k (W : Perm I) (w : W ∈ A) : W r = P r :=
      by_contra fun u => m ((D.right _ _).mpr ⟨h,W,w,u⟩)
    exact (k T t).trans (k V v).symm
  rfl

theorem Active.equal {T V : Perm I} (t : T ∈ A) (v : V ∈ A)
    (same : ∀ i, traceOn a (S i) T = traceOn a (S i) V) : T = V := by
  apply Equiv.ext
  intro r
  by_cases m : ∃ i, Sum.inr r ∈ sites a (S i)
  · obtain ⟨i,k⟩ := m
    exact trace_eq_iff.mp (same i) _ k
  push Not at m
  exact (D.fixed r m T t).trans (D.fixed r m V v).symm

variable (box : ∀ i, Rectangle A c (U i))
include box

theorem Active.rectangle (i) : Rectangle A c (sites a (S i)) := by
  intro T t V v
  obtain ⟨Q,q,R,w,h,k,e⟩ := box i T t V v
  exact ⟨Q,q,R,w,D.shrink i t v h,D.shrink i v t k,e⟩

theorem Active.combine (w : ∀ i, ↥(traces a A (S i))) (J : Finset (Fin n)) :
    ∃ T ∈ A, ∀ i ∈ J, traceOn a (S i) T = (w i).val := by
  induction J using Finset.induction_on with
  | empty => exact ⟨P,D.base,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨T,t,s⟩ := ih
    obtain ⟨V,v,k⟩ := mem_image.mp (w i).property
    obtain ⟨Q,q,_,_,h,_⟩ := D.rectangle box i V v T t
    refine ⟨Q,q,?_⟩
    intro j hj
    rcases mem_insert.mp hj with eq|m
    · subst j
      exact (trace_eq_iff.mpr (fun r u => (h r).trans (if_pos u))).trans k
    apply Eq.trans _ (s j m)
    apply trace_eq_iff.mpr
    intro r u
    exact (h r).trans (if_neg (disjoint_left.mp (D.apart j i (by rintro rfl;contradiction)) u))

theorem Active.bijective : Function.Bijective (projection a A S) := by
  constructor
  · intro T V eq
    exact Subtype.ext (D.equal T.property V.property fun i => congrArg Subtype.val (congrFun eq i))
  intro w
  obtain ⟨T,t,s⟩ := D.combine box w univ
  exact ⟨⟨T,t⟩,funext fun i => Subtype.ext (s i (mem_univ i))⟩

variable (G : Solid a B) (ok : ∀ T ∈ A, Allowed E T)
include G ok

theorem Active.product :
    A.card = ∏ i, (2 + (internalBonds a A (S i)).card) := by
  have h := Fintype.card_congr (Equiv.ofBijective _ (D.bijective box))
  rw [Fintype.card_coe,Fintype.card_pi] at h
  refine h.trans (prod_congr rfl fun i _ => ?_)
  rw [Fintype.card_coe,(D.local_support G ok i).1]

theorem Active.full (T : Perm I) :
    T ∈ A ↔ ∀ r, ∃ V ∈ A, V r = T r := by
  refine ⟨fun t r => ⟨T,t,rfl⟩,?_⟩
  intro used
  have t : Allowed E T := by
    intro r
    obtain ⟨V,v,e⟩ := used r
    rw [← e]
    exact ok V v _
  have m (i) : traceOn a (S i) T ∈ traces a A (S i) := by
    obtain ⟨V,v,h⟩ := (D.local_support G ok i).2 T ⟨t,fun r _ => used r⟩
    exact mem_image.mpr ⟨V,v,trace_eq_iff.mpr h⟩
  obtain ⟨W,w,s⟩ := D.combine box (fun i => ⟨_,m i⟩) univ
  have eq : W = T := by
    apply Equiv.ext
    intro r
    by_cases k : ∃ i, Sum.inr r ∈ sites a (S i)
    · obtain ⟨i,h⟩ := k
      exact trace_eq_iff.mp (s i (mem_univ i)) _ h
    push Not at k
    obtain ⟨V,v,e⟩ := used r
    exact (D.fixed r k W w).trans ((D.fixed r k V v).symm.trans e)
  exact eq ▸ w

assert_kernel_only Active.product
assert_kernel_only Active.full
end
end TetraStereo.Clar.Hex.Strip
