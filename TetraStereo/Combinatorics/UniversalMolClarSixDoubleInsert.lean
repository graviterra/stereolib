import TetraStereo.Combinatorics.UniversalMolClarSixDoubleSublists

/-! # Adding distinct imaginary probes and selecting their surviving sublists
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {i j : Bool} {A D U : Finset ℂ} {x y : ℂ}

structure Spare (D : Finset ℂ) (x : ℂ) : Prop where
  above : 0 < x.im
  neg : conj x = -x
  fresh : x ∉ D

theorem Spare.on (s : Spare D x) (u : A ⊆ D) : Spare A x :=
  ⟨s.above,s.neg,fun m => s.fresh (u m)⟩

theorem Spare.card (s : Spare D x) (u : A ⊆ D) (i : Bool) :
    (addIf i x A).card = A.card+i.toNat := add_card i (s.on u).fresh

theorem Spare.axis (s : Spare D x) (a : Line A) (i : Bool) :
    Line (addIf i x A) := by
  cases i
  · exact a
  refine ⟨insert_above s.above a.above,?_⟩
  intro z h
  rcases mem_insert.mp h with rfl|m
  · exact s.neg
  exact a.neg z m

theorem line_subset (w : Line D) (v : A ⊆ D) : Line A :=
  ⟨fun _ t => w.above _ (v t),fun _ t => w.neg _ (v t)⟩

theorem both_spare (w : Line D) (s : Spare D x) (t : Spare D y) (e : x ≠ y)
    (u : A ⊆ D) (i j : Bool) :
    Line (addIf i x (addIf j y A)) ∧
      (addIf i x (addIf j y A)).card = A.card+i.toNat+j.toNat := by
  have a := t.axis (line_subset w u) j
  have b : Spare (addIf j y A) x := by
    refine ⟨s.above,s.neg,?_⟩
    cases j
    · exact (s.on u).fresh
    exact fun m => (s.on u).fresh ((mem_insert.mp m).resolve_left e)
  exact ⟨b.axis a i,
    by rw [b.card (Subset.refl _) i,t.card u j,Nat.add_right_comm]⟩

theorem total (v : Fresh U x) (w : Fresh (insert x U) y) (d : D = upright n) (u : Above U) :
    Above (list D U true true (root x) (root y)) ∧
      (list D U true true (root x) (root y)).card = n+2+U.card := by
  have h : list D U true true (root x) (root y) = folded n (insert y (insert x U)) := by
    simp only [d,list,addIf,if_true,folded,image_insert,union_insert]
    exact insert_comm _ _ _
  have f := insert_above w.above (insert_above v.above u)
  rw [h,folded_count _ f,w.size,v.size]
  exact ⟨folded_above _ f,by omega⟩

assert_kernel_only both_spare
assert_kernel_only total
end
end TetraStereo.Clar.Six.Double
