import TetraStereo.Combinatorics.HexagonFrameDecide
import TetraStereo.Combinatorics.HexagonCageLocal
import TetraStereo.Combinatorics.HexagonFrameLinks

/-!
# Deciding which rings need no free choice

A third arm forces the displayed pole pair. At each of the four
remaining centres check for an overlap that presents a different
opposite pair. Such a presentation would put the original pair
at squared distance 11/3, ruling out the original boat.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame

variable {I : Type} {G : I → I → Prop} {p : I → V} {hands : List (Hand I)}
  {r : Ring I} {a b c : V}

section Computation

variable (G : I → I → Prop) [DecidableEq I] [DecidableRel G]

variable [Fintype I]

/-- The given orientation could be the source of an overlap. -/
def Candidate (r : Ring I) : Prop :=
  (Cycle G r ∧ Third G r) ∨ ∃ w d y, Legal G (.two r w d y)

instance instCandidateDecidable (r : Ring I) : Decidable (Candidate G r) := by
  unfold Candidate
  infer_instance

def Conflict (r : Ring I) : Prop :=
  Candidate G ⟨r.a,r.u,r.c,r.z,r.b,r.x⟩ ∨
  Candidate G ⟨r.u,r.c,r.z,r.b,r.x,r.a⟩ ∨
  Candidate G ⟨r.z,r.b,r.x,r.a,r.u,r.c⟩ ∨
  Candidate G ⟨r.b,r.x,r.a,r.u,r.c,r.z⟩

instance instConflictDecidable (r : Ring I) : Decidable (Conflict G r) := by
  unfold Conflict
  infer_instance

/-- Every third arm is mandatory. Any incompatible candidate forces a
chair in the displayed order. If both rules apply the full model is empty. -/
def pin (r : Ring I) : Option Bool :=
  if Cycle G r ∧ Third G r then some true
  else if Conflict G r then some false else none

end Computation

theorem Model.candidate (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    (h : Candidate G r) : ∃ a b c, Form p r a b c (boat p r) := by
  rcases h with ⟨hr, ht⟩ | ⟨w,d,y,h⟩
  · obtain ⟨w,y,h⟩ := (m.girth s).third s hr ht
    obtain ⟨a,b,c,f,_⟩ := m.local_form s h
    exact ⟨a,b,c,f⟩
  · obtain ⟨a,b,c,f,_⟩ := m.local_form s h
    exact ⟨a,b,c,f⟩

theorem Form.other_pairs {i : Bool} (t : Form p r a b c i) :
    ‖p r.a - p r.z‖^2 = 11/3 ∧ ‖p r.b - p r.u‖^2 = 11/3 := by
  rw [t.A,t.Z,t.B,t.U, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  exact (t.tetra.opposites i).2

theorem Model.conflict (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    (h : Conflict G r) : boat p r = false := by
  have hd : ‖p r.c - p r.x‖^2 = 11/3 := by
    rcases h with h|h|h|h
    · obtain ⟨_,_,_,t⟩ := m.candidate s h
      rw [norm_sub_rev]
      exact t.other_pairs.2
    · obtain ⟨_,_,_,t⟩ := m.candidate s h
      exact t.other_pairs.1
    · obtain ⟨_,_,_,t⟩ := m.candidate s h
      exact t.other_pairs.2
    · obtain ⟨_,_,_,t⟩ := m.candidate s h
      rw [norm_sub_rev]
      exact t.other_pairs.1
  norm_num [boat, hd]

theorem Model.pin_correct [Fintype I] [DecidableEq I] [DecidableRel G]
    (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    (_t : Form p r a b c (boat p r)) {i : Bool} (hi : pin G r = some i) :
    i = boat p r := by
  unfold pin at hi
  split at hi
  next h => exact (Option.some.inj hi).symm.trans (m.third s h.1 h.2).symm
  next =>
    split at hi
    next h => exact (Option.some.inj hi).symm.trans (m.conflict s h).symm
    contradiction

assert_kernel_only Model.candidate
assert_kernel_only Model.conflict
assert_kernel_only Model.pin_correct

end TetraStereo.Combinatorics.HexagonCage
