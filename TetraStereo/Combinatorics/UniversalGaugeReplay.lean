import TetraStereo.Combinatorics.UniversalGaugeJoin
import TetraStereo.Combinatorics.UniversalGaugeCoordinates
import TetraStereo.Combinatorics.UniversalGaugePinnedReadings

/-! # Executable checks of closure, witness extraction and empty domains -/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

namespace Replay
open Join

def triangle (inverted : Bool) (i : Fin 3) : List (Row (Fin 3) Bool) :=
  [false,true].map fun b j =>
    if j = i then some b else if j = i+1 then some (b ^^ (inverted && i == 2)) else none

def sites := List.finRange 3

#guard (realize sites (triangle false)).isSome
#guard (realize sites (triangle true)).isNone
#guard (realize sites (fun i : Fin 3 => if i = 0 then [fun _ => none] else triangle true i)).isSome
#guard (realize sites (fun i : Fin 3 => if i = 1 then [fun _ => none] else triangle true i)).isSome
#guard (realize sites (fun i : Fin 3 => if i = 2 then [fun _ => none] else triangle true i)).isSome
#guard (realize sites (fun i : Fin 3 => if i = 0 then [] else triangle false i)).isNone
#guard (realize sites (fun _ : Fin 0 => ([] : List (Row (Fin 3) Bool)))).isSome
#guard (realize sites (fun i : Fin 3 => if i = 2 then triangle true i ++
  [fun _ => some true] else triangle true i)).bind (fun p => p 0) == some true

def link (i j : Fin 3) (same : Bool) (w : ℚ) : Reading (Fin 3) ℚ :=
  ⟨i,j,fun a b => if (a == b) == same then 0 else w⟩

def sample := [link 0 1 true 7,link 1 2 true 4,link 2 0 false 9]
def z := atCell (compute ratOps sample)

#guard (solveMeter ratOps sample).1.1 == 4
#guard (solveMeter ratOps sample).2 ≤ 8*3 + 2*6^3 + 2*6 + 2*3*6
#guard (solve ratOps [link 1 1 false 3]).1 == 3
#guard (solve ratOps (sample ++ [link 1 2 true 10])).1 == 7
#guard (queryPins ratOps z (literals 3) [(0,true),(0,false)]).isNone
#guard (queryPins ratOps z (literals 3) [(0,true),(2,true)]).map Prod.fst == some 9

def sampleFrame : Frames (Fin 2) (Fin 1) where
  owner := fun _ => 0
  ref i := if i = 0 then ![0,0,0] else ![1,1,0]
  moving i b := if i = 0 then ![0,0,0] else if b then ![1,2,0] else ![3,0,0]

#guard (solve lengthOps (sampleFrame.rows Prod.mk [(0,1)])).1 == (2,5)
#guard bits (solve lengthOps (sampleFrame.rows Prod.mk [(1,0)])).2 0
#guard (solve ratOps (sampleFrame.rows squaredGap [(0,1)])).1 == 3
#guard lengthOps.le (8,2) (2,0) && lengthOps.le (2,0) (8,2)
#guard (solve lengthOps ([] : List (Reading (Fin 0) (ℚ × ℚ)))).1 == (0,0)

end Replay

end TetraStereo.Combinatorics.UniversalStereo.Gauge
