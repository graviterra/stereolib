import TetraStereo.Combinatorics.UniversalMolClarSixCurveMulti

/-! # Find a compressing qubit row over the natural numbers
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

variable {J V : Type*} {i : J} {L : List J}
  [AddCommGroup V] [Module ℂ V] {F : V →ₗ[ℂ] Family J}

def face (F : V →ₗ[ℂ] Family J) (i : J) (u : Pair) := (slice i u).comp F

theorem face_eq (h : ∀ x, Multi (i::L) (F x)) (r s : ℕ) :
    combine (face F i (pair 1 0)) (face F i (pair 0 1)) r s = face F i (pair r s) := by
  apply LinearMap.ext
  intro x
  funext u
  exact ((h x).combine_at _ _ _).symm

theorem joint (h : ∀ x, Multi (i::L) (F x)) (e : Function.Injective F) {r s : ℕ} (p : 0 < r)
    {x : V} (g : face F i (pair r s) x = 0) (b : face F i (pair 0 1) x = 0) : x = 0 := by
  rw [←face_eq h r s,combine,add_apply,smul_apply,smul_apply,b,smul_zero,add_zero] at g
  have a := (smul_eq_zero.mp g).resolve_left (Nat.cast_ne_zero.mpr p.ne')
  exact e (((h x).detect a b).trans (map_zero F).symm)

variable [FiniteDimensional ℂ V]

theorem no_collapse {A B : V →ₗ[ℂ] Family J}
    (m : ∀ x, A x = 0 → B x ∈ LinearMap.range A)
    (j : ∀ x, A x = 0 → B x = 0 → x = 0) (p : 0 < Module.finrank ℂ V) :
    0 < dim A := by
  by_contra! w
  haveI : Subsingleton (LinearMap.range A) :=
    Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero w)
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos p
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have u : A x = 0 := congrArg Subtype.val (Subsingleton.elim (A.rangeRestrict x) 0)
  have v : B x = 0 := congrArg Subtype.val
    (Subsingleton.elim (⟨B x,m x u⟩ : LinearMap.range A) 0)
  exact n (j x u v)

theorem compress (h : ∀ x, Multi (i::L) (F x)) (e : Function.Injective F)
    (p : 0 < Module.finrank ℂ V) :
    ∃ r s : ℕ, 0 < r ∧ 0 < dim (face F i (pair r s)) ∧
      ∀ x, face F i (pair r s) x = 0 →
        face F i (pair 0 1) x ∈ LinearMap.range (face F i (pair r s)) := by
  obtain ⟨r,s,t,m⟩ := good_pencil (face F i (pair 1 0)) (face F i (pair 0 1))
  rw [face_eq h r s] at m
  exact ⟨r,s,t,no_collapse m (fun _ => joint h e t) p,m⟩

assert_kernel_only compress
end
end TetraStereo.Clar.Six.Curve
