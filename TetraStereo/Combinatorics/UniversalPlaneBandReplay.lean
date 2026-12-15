import TetraStereo.Combinatorics.UniversalPlaneFive
import TetraStereo.Combinatorics.UniversalPlaneMinimum

/-!
# Boundary examples for the signed incidence solver
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Replay
open NAE

def x : Literal 1 := (0,false)
def y : Literal 1 := (0,true)

def uniform : Fin 1 → Clause 1 := fun _ => (x,x,x)
def alternating : Fin 1 → Clause 1 := fun _ => (x,y,x)
def adjacent : Fin 1 → Clause 1 := fun _ => (x,x,y)
def empty : Fin 0 → Clause 1 := fun _ => (x,x,y)
def conflict : Fin 2 → Clause 1 := fun j => if j = 0 then (x,x,x) else (y,y,y)
def expanded := fun j => (Three.expand conflict).get j

#guard !(bandM uniform 0 1).out
#guard (bandM uniform (1/16) (17/16)).out
#guard !(bandM alternating (24/16) (24/16)).out
#guard (bandM alternating (25/16) (25/16)).out
#guard !(bandM adjacent (39/16) (39/16)).out
#guard (bandM adjacent (5/2) (5/2)).out
#guard !(bandM adjacent (13/8) (17/8-1/1000)).out
#guard (bandM adjacent (13/8) (17/8)).out
#guard !(bandM uniform (41/16-49/100) (41/16+49/100)).out
#guard (bandM uniform (41/16-1/2) (41/16+1/2)).out
#guard !(bandM adjacent 4 (15/4)).out
#guard (bandM empty 4 (15/4)).out
#guard !(bandM expanded (41/16) (41/16)).out
#guard (bandM expanded (41/16-1/2) (41/16+1/2)).out
#guard (minimumM empty).out == 0
#guard (minimumM alternating).out == 0
#guard (minimumM alternating).steps == binaryCost 1 1 + 6
#guard (minimumM adjacent).out == 1/4
#guard (minimumM uniform).out == 1/2
#guard (minimumM expanded).out == 1/2

end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Replay
