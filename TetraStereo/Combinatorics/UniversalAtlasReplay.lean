import TetraStereo.Combinatorics.UniversalAtlasAvailable
import TetraStereo.Combinatorics.UniversalAtlasFixture
import TetraStereo.Combinatorics.UniversalAtlasDecision

/-!
# End-to-end table checks for two tetrahedra

Use ABC as the common base and write u = XY² for the remaining
squared separation. Rows A, B, C leave two distinct possibilities.
Adding row X specifies the separation. Row Y can then be omitted.
In particular, availability of all requested rows still permits an
impossible input, as illustrated by u = 15.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Replay
open Fixture

def four (u : ℚ) : Observations Label :=
  fun i j => if i.val < 4 then some (D u i j) else none

def three : Observations Label :=
  fun i j => if i.val < 3 then some (D 3 i j) else none

def partialM (u : ℚ) (s t : Sense) :=
  inspectM 0 (four u) (zeroFill (four u)) (cs s t)
#guard (denseM 0 (D 3) (cs .positive .positive)).out
#guard !(denseM 0 (D 3) (cs .positive .negative)).out
#guard (denseM 0 (D 27) (cs .positive .negative)).out
#guard !(denseM 0 (D 27) (cs .positive .positive)).out
#guard !(denseM 0 (D 15) []).out
#guard !(availableM 0 three).out
#guard (availableM 0 (four 3)).out
#guard (availableM 0 (four 15)).out
#guard (availableM 0 (four 27)).out
#guard (partialM 3 .positive .positive).out
#guard !(partialM 3 .positive .negative).out
#guard (partialM 27 .positive .negative).out
#guard !(partialM 27 .positive .positive).out
#guard !(partialM 15 .positive .positive).out

theorem dense_iff (u : ℚ) (s t : Sense) :
    (denseM 0 (D u) (cs s t)).out = true ↔ u = if s = t then 3 else 27 := by
  have lift : liftQ (D u) = table (u:ℝ) := funext fun i => funext fun j => table_cast u i j
  rw [denseM_iff,lift,global_iff]
  split <;> norm_cast

theorem impossible : (denseM 0 (D 15) []).out = false := by
  rw [← Bool.not_eq_true,denseM_iff]
  rintro ⟨p,h,_⟩
  have tab (i j : Label) : ‖p i-p j‖^2 = table ((15:ℚ):ℝ) i j :=
    (h i j).trans (table_cast 15 i j)
  have bad := possibilities tab
  norm_num at bad

private theorem matches_four (u : ℚ) : Matches (four u) (D u) := by
  intro i j d h
  unfold four at h
  split at h
  · exact Option.some.inj h
  contradiction

private theorem forced {u : ℚ} {T : Label → Label → ℚ} (eq : Matches (four u) T)
    (pose : MetricPose (liftQ T)) : T = D u := by
  obtain ⟨p,d,_⟩ := pose
  have row (i j : Label) (lt : i.val < 4) : T i j = D u i j :=
    eq i j _ (by simp only [four,if_pos lt])
  have sym (i j : Label) : D u i j = D u j i := by
    fin_cases i <;> fin_cases j <;> rfl
  apply liftQ_injective
  funext i j
  by_cases a : i.val < 4
  · exact congrArg Rat.cast (row i j a)
  by_cases b : j.val < 4
  · rw [← d,norm_sub_rev,d]
    exact congrArg Rat.cast ((row j i b).trans (sym j i))
  have ai : i = 4 := by fin_cases i <;> first | rfl | exact (a (by decide)).elim
  have bj : j = 4 := by fin_cases j <;> first | rfl | exact (b (by decide)).elim
  rw [ai,bj,← d,sub_self,norm_zero]
  change (0:ℝ)^2 = ((0:ℚ):ℝ)
  norm_num

/-- Even for inconsistent data, deleting the fifth row preserves
the decision on every list of spatial requests. -/
theorem inspect_eq (u : ℚ) (ready : (availableM 0 (four u)).out = true) (requests : List (Constraint Label)) :
    (inspectM 0 (four u) (zeroFill (four u)) requests).out =
      (denseM 0 (D u) requests).out := by
  apply Bool.eq_iff_iff.mpr
  rw [inspectM_iff,denseM_iff]
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨p,d,inj,_⟩ := id g
    rwa [forced h ⟨p,d,inj⟩] at g
  intro g
  obtain ⟨p,d,inj,_⟩ := id g
  have matchReal (i j : Label) (v : ℚ) (h : four u i j = some v) :
      liftQ (D u) i j = (v:ℝ) := congrArg Rat.cast (matches_four u i j v h)
  have eq := liftQ_injective (available_forces ready ⟨p,d,inj⟩ matchReal)
  simpa only [eq] using And.intro (matches_four u) g

theorem partial_iff (u : ℚ) (ready : (availableM 0 (four u)).out = true) (s t : Sense) :
    (partialM u s t).out = true ↔ u = if s = t then 3 else 27 := by
  rw [partialM,inspect_eq u ready,dense_iff]

assert_kernel_only inspect_eq
assert_kernel_only partial_iff

assert_kernel_only dense_iff
assert_kernel_only impossible

end TetraStereo.Combinatorics.UniversalStereo.Atlas.Replay
