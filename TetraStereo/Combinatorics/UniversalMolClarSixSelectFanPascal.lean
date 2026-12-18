import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanRecurrence
import Mathlib.Data.Nat.Choose.Basic

/-! # A cubical Hopf–Stiefel obstruction
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J K I : Type*} [Fintype I] [Fintype J] [Fintype K] {N : ℕ}
  {c : Paint (J ⊕ K) I} {A : List J} {B : List K} {i : J} {j : K}

theorem Guard.pascal (h : Guard c N) (m : 0 < N) (a : (i::A).Nodup) (b : (j::B).Nodup) :
    mass c N (i::A) (j::B) (A.length+B.length) =
      (((A.length+B.length).choose A.length : ℕ) : ZMod 2) := by
  induction A generalizing i j B with
  | nil =>
    induction B generalizing j with
    | nil => simp
    | cons r B ih =>
      simp only [List.length_nil,List.length_cons,zero_add]
      rw [h.recurrence m a b,mass_left,zero_add]
      simpa using ih b.of_cons
  | cons s A ih =>
    induction B generalizing j with
    | nil =>
      simp only [List.length_nil,List.length_cons,add_zero]
      rw [h.recurrence m a b,mass_right,add_zero]
      simpa using ih a.of_cons b
    | cons r B rh =>
      simp only [List.length_cons,Nat.succ_add]
      rw [h.recurrence m a b]
      have x := ih a.of_cons b
      have y := rh b.of_cons
      simp only [List.length_cons,Nat.succ_add] at x y
      rw [x,Nat.add_succ A.length B.length,y]
      conv_rhs => rw [Nat.choose_succ_succ,Nat.cast_add]

theorem Guard.obstruction (h : Guard c N) (m : 0 < N) {p q : ℕ}
    (a : Fintype.card J = p+1) (b : Fintype.card K = q+1)
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0) : p+q < Fintype.card I := by
  obtain ⟨i,A,e⟩ := List.exists_cons_of_ne_nil
    (show (univ : Finset J).toList ≠ [] from by
      intro t; have u := congrArg List.length t; simp [a] at u)
  obtain ⟨j,B,f⟩ := List.exists_cons_of_ne_nil
    (show (univ : Finset K).toList ≠ [] from by
      intro t; have u := congrArg List.length t; simp [b] at u)
  have d : (i::A).Nodup := e ▸ (univ : Finset J).nodup_toList
  have t : (j::B).Nodup := f ▸ (univ : Finset K).nodup_toList
  have u : A.length = p := by simpa [a] using (congrArg List.length e).symm
  have v : B.length = q := by simpa [b] using (congrArg List.length f).symm
  have s := h.pascal m d t
  rw [u,v] at s
  exact lt_of_not_ge fun z => r (s.symm.trans (h.zero m d t z))

assert_kernel_only Guard.pascal
assert_kernel_only Guard.obstruction
end
end TetraStereo.Clar.Six.Fan
