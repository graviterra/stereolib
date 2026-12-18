import TetraStereo.Combinatorics.UniversalMolClarStripAssembly

/-! # The coefficient tensor on the chain restrictions

Fix a reference supported matching. Vary just one chain while
keeping the reference outside. The ratio of the two coefficients
is a well-defined function of the new local restriction. The
coefficient of any matching is the reference coefficient times
the product of its local ratios.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P T : Perm I}
  {A : Finset (Perm I)} {c : Perm I → ℂ} {n : ℕ} {U : Fin n → Finset (Sites I)}
  {a : Chart E} {B : Finset Point} {S : Fin n → Finset (Face B)}

def FixedOff (P : Perm I) (V : Finset (Sites I)) (T : Perm I) :=
  ∀ r, Sum.inr r ∉ V → T r = P r

def RatioTable (a : Chart E) (A : Finset (Perm I)) (S : Fin n → Finset (Face B)) :=
  (i : Fin n) → ↥(traces a A (S i)) → ℂ

variable (D : Active a A P U S) (box : ∀ i, Rectangle A c (U i))
include D box

theorem Active.coordinate (i) (z : ↥(traces a A (S i))) :
    ∃ V ∈ A, traceOn a (S i) V = z.val ∧ FixedOff P (sites a (S i)) V := by
  obtain ⟨T,t,h⟩ := mem_image.mp z.property
  obtain ⟨V,v,_,_,k,_⟩ := D.rectangle box i T t P D.base
  exact ⟨V,v,(trace_eq_iff.mpr (fun r m => (k r).trans (if_pos m))).trans h,
    fun r m => (k r).trans (if_neg m)⟩

variable (nz : ∀ Q ∈ A, c Q ≠ 0)
include nz

theorem Active.assemble_coeff (F : Fin n → Perm I) (on : ∀ i, F i ∈ A)
    (pick : ∀ i, Splice (sites a (S i)) T P (F i)) (J : Finset (Fin n)) :
    ∃ V ∈ A, (∀ r, V r = if ∃ i ∈ J, Sum.inr r ∈ sites a (S i) then T r else P r) ∧
      c V = c P * ∏ i ∈ J, (c (F i) / c P) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨P,D.base,by simp,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨V,v,b,h⟩ := ih
    obtain ⟨Y,y,X,_,s,k,e⟩ := D.rectangle box i (F i) (on i) V v
    have ex : X = P := by
      apply Equiv.ext
      intro r
      rw [k r]
      split
      · next m =>
        have miss : ¬∃ j ∈ J, Sum.inr r ∈ sites a (S j) := by
          rintro ⟨j,g,n⟩
          exact disjoint_left.mp (D.apart i j (by rintro rfl;contradiction)) m n
        rw [b,if_neg miss]
      · next m => rw [pick i,if_neg m]
    refine ⟨Y,y,?_,?_⟩
    · intro r
      rw [s r,pick i,b]
      by_cases m : Sum.inr r ∈ sites a (S i)
      · rw [if_pos m,if_pos m,if_pos (show ∃ j ∈ insert i J, Sum.inr r ∈ sites a (S j)
          from ⟨i,mem_insert_self _ _,m⟩)]
      simp [-mem_sites,m]
    rw [ex,h] at e
    rw [prod_insert hi]
    have u := nz _ D.base
    apply mul_right_cancel₀ u
    rw [e]
    field_simp

theorem Active.ratios :
    ∃ R : RatioTable a A S,
      (∀ i z, R i z ≠ 0) ∧
      (∀ i, R i (projection a A S ⟨P,D.base⟩ i) = 1) ∧
      (∀ T (t : T ∈ A) i, FixedOff P (sites a (S i)) T →
        R i (projection a A S ⟨T,t⟩ i) = c T / c P) ∧
      ∀ T (t : T ∈ A), c T = c P * ∏ i, R i (projection a A S ⟨T,t⟩ i) := by
  choose V on use outside using D.coordinate box
  let R : RatioTable a A S := fun i z => c (V i z) / c P
  have coord (T) (t : T ∈ A) (i) (m : FixedOff P (sites a (S i)) T) :
      R i (projection a A S ⟨T,t⟩ i) = c T / c P := by
    let z := projection a A S ⟨T,t⟩ i
    have h : V i z = T := by
      apply Equiv.ext
      intro r
      by_cases u : Sum.inr r ∈ sites a (S i)
      · exact trace_eq_iff.mp (use i z) r u
      exact (outside i z r u).trans (m r u).symm
    exact congrArg (fun Q => c Q / c P) h
  refine ⟨R,fun i z => div_ne_zero (nz _ (on i z)) (nz _ D.base),?_,coord,?_⟩
  · intro i
    rw [coord P D.base i (fun _ _ => rfl),div_self (nz _ D.base)]
  intro T t
  let w := projection a A S ⟨T,t⟩
  let F (i) := V i (w i)
  have pick (i) : Splice (sites a (S i)) T P (F i) := by
    intro r
    split
    · next m => exact trace_eq_iff.mp (use i (w i)) r m
    · next m => exact outside i (w i) r m
  obtain ⟨Q,_,k,h⟩ := D.assemble_coeff box nz F (fun i => on i (w i)) pick univ
  have eq : Q = T := by
    apply Equiv.ext
    intro r
    rw [k]
    split
    · rfl
    · next m =>
      exact (D.fixed r (fun i x => m ⟨i,mem_univ _,x⟩) _ t).symm
  rw [eq] at h
  exact h

assert_kernel_only Active.ratios
end
end TetraStereo.Clar.Hex.Strip
