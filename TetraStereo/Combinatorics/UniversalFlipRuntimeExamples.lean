import TetraStereo.Combinatorics.UniversalFlipRuntime
import TetraStereo.Combinatorics.UniversalFlipRuntimeCuts

/-!
# Rational four-ring, singleton and rejection replays

All interval entries are squared distances. The two Cartesian inputs
are exact mirror images, both admissible in the two ring boxes. The
larger box includes its first planar state at the upper endpoint.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Replay

open UniversalStereo.Shape

def ring (d : ℚ) : Six := ⟨117/50,d,117/50,117/50,d,117/50⟩

def pose (h : ℚ) : QPose :=
  ![![3/4,3/4,0], ![-3/4,3/4,h], ![-3/4,-3/4,0], ![3/4,-3/4,h]]

def up := pose (3/10)
def down := pose (-3/10)
def lower := ring (9/2)
def touching := ring (117/25)
def short := ring (46799/10000)

theorem opposite :
    (orientM up).out = 27/20 ∧ (orientM down).out = -27/20 := by
  decide +kernel

theorem diagonal_replay :
    (motionM lower touching up down).out = some true ∧
    (motionM lower short up down).out = some false := by
  decide +kernel

theorem diagonal_motion :
    JoinedIn (region lower.table touching.table) (cart up) (cart down) ∧
    ¬ JoinedIn (region lower.table short.table) (cart up) (cart down) :=
  ⟨(motionM_true _ _ _ _).mp diagonal_replay.1,
   ((motionM_false _ _ _ _).mp diagonal_replay.2).2⟩

def square : Six := ⟨9/4,9/2,9/4,9/4,9/2,9/4⟩

/-- A nonflat singleton permits a stationary path but no inversion.
The flat singleton also passes the endpoint guard. -/
theorem singletons :
    (motionM lower lower up up).out = some true ∧
    (motionM lower lower up down).out = some false ∧
    (motionM square square (pose 0) (pose 0)).out = some true ∧
    (lockedM square square).out = false := by
  decide +kernel

def impossible : Six := ⟨1,1,9,1,1,1⟩

/-- One reversed box, one ordered but infeasible box, and one valid box
with an inadmissible second endpoint. None signals endpoint rejection. -/
theorem rejections :
    (orderedM touching lower).out = false ∧
    (motionM touching lower up down).out = none ∧
    (orderedM impossible impossible).out = true ∧
    (lockedM impossible impossible).out = false ∧
    (motionM impossible impossible up down).out = none ∧
    (motionM lower touching up (pose 0)).out = none := by
  decide +kernel

theorem impossible_empty : region impossible.table impossible.table = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  have e : (fun i j => ‖p i-p j‖^2) = impossible.table :=
    funext fun i => funext fun j => le_antisymm (hp i j).2 (hp i j).1
  have det := gramOf_det p
  rw [e] at det
  have pos := (sq_nonneg _).trans_eq det.symm
  have last (x : ℝ) (v : Fin 2 → ℝ) : Matrix.vecCons x v 2 = v 1 := rfl
  norm_num [gramOf,Matrix.det_fin_three,impossible,Six.table,last] at pos

assert_kernel_only opposite
assert_kernel_only diagonal_replay
assert_kernel_only diagonal_motion
assert_kernel_only singletons
assert_kernel_only rejections
assert_kernel_only impossible_empty

end TetraStereo.Combinatorics.Universal.Flip.Replay
