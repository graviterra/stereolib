import TetraStereo.Combinatorics.UniversalPathCycleShapes

/-!
# Which local hands determine the unmeasured diameter?

The criterion holds for each target realization separately. A single
absolute hand never suffices. Any two windows meeting different lifted
labels fix both the diameter and the proper-motion class. The hands are
ordered signs on four consecutive labels, without ligand priority rules.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
open HexagonStrip HexagonCage Atlas.Height
noncomputable section

variable {p q : Label → V}

def Both (S : Set Label) :=
  (∃ i ∈ S, through4 i = false) ∧ (∃ i ∈ S, through4 i = true)

def Determines (p : Label → V) (S : Set Label) :=
  ∀ q : Label → V, Reads q → (∀ i ∈ S, hand p i = hand q i) → table p = table q

theorem both_proper (rp : Reads p) (rq : Reads q) {S : Set Label}
    (both : Both S) (same : ∀ i ∈ S, hand p i = hand q i) : Proper p q := by
  obtain ⟨w,h⟩ := classify rp
  obtain ⟨v,g⟩ := classify rq
  have sameCode (i) (hi : i ∈ S) : choice w i = choice v i :=
    (pose_hand w v i).mp ((proper_hand h i).symm.trans
      ((same i hi).trans (proper_hand g i)))
  obtain ⟨⟨i,hi,a⟩,⟨j,hj,b⟩⟩ := both
  have code : w = v := Prod.ext (by simpa [choice,a] using sameCode i hi)
    (by simpa [choice,b] using sameCode j hj)
  subst v
  apply (orbit_eq ⟨p,rp⟩ ⟨q,rq⟩).mp
  exact ((orbit_eq _ ⟨_,pose_reads w⟩).mpr h).trans ((orbit_eq _ _).mpr g).symm

theorem poses_same_table (w v : Code) :
    table (pose w) = table (pose v) ↔ (w.1 ^^ w.2) = (v.1 ^^ v.2) := by
  rw [pose_table,pose_table]
  constructor
  · intro e
    exact table_inj (Subtype.ext e)
  exact fun e => congrArg (fun b => table (point b)) e

private def switch (w : Code) (t : Bool) : Code :=
  if t then (w.1,!w.2) else (!w.1,w.2)

/-- An absent class of windows can be changed independently,
even if every available hand in the other class is given. -/
theorem alternative (rp : Reads p) (t : Bool) :
    ∃ q, Reads q ∧ (∀ i, through4 i ≠ t → hand p i = hand q i) ∧ table p ≠ table q := by
  obtain ⟨w,h⟩ := classify rp
  refine ⟨pose (switch w t),pose_reads _,?_,?_⟩
  · intro i n
    rw [proper_hand h,pose_hand]
    cases t <;> simp [choice,switch,n]
  intro eq
  have e : table (pose w) = table (pose (switch w t)) :=
    (funext fun i => funext fun j => (Plane.proper_distances h i j).symm).trans eq
  have impossible : ∀ a : Code, ∀ b : Bool,
      (a.1 ^^ a.2) ≠ ((switch a b).1 ^^ (switch a b).2) := by decide +kernel
  exact impossible _ _ ((poses_same_table _ _).mp e)

theorem determines_iff (rp : Reads p) (S : Set Label) : Determines p S ↔ Both S := by
  constructor
  · intro det
    have meets (t : Bool) : ∃ i ∈ S, through4 i = t := by
      by_contra! no
      obtain ⟨q,rq,h,ne⟩ := alternative rp t
      exact ne (det q rq (fun i hi => h i (no i hi)))
    exact ⟨meets false,meets true⟩
  intro both q rq same
  exact funext fun i => funext fun j =>
    Plane.proper_distances (both_proper rp rq both same) i j

theorem two_hands (rp : Reads p) (i j : Label) :
    Determines p {i,j} ↔ through4 i ≠ through4 j := by
  rw [determines_iff rp]
  simp only [Both,Set.mem_insert_iff,Set.mem_singleton_iff,or_and_right,
    exists_or,exists_eq_left]
  cases through4 i <;> cases through4 j <;> decide

theorem one_fails (rp : Reads p) (i : Label) : ¬ Determines p {i} := by
  simpa using mt (two_hands rp i i).mp (not_not_intro rfl)

assert_kernel_only both_proper
assert_kernel_only poses_same_table
assert_kernel_only alternative
assert_kernel_only determines_iff
assert_kernel_only two_hands
assert_kernel_only one_fails
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
