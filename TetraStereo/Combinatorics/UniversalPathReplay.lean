import TetraStereo.Combinatorics.UniversalPathProgram

/-! # Exact rational replays of the indexed decision and its moves

Guards are executable regression checks, separate from kernel theorems.
The 5 by 5 example provides just 24 forward entries on disjoint labels. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Replay
open Atlas

private abbrev XYZ := ℚ × ℚ × ℚ

private def square (p q : XYZ) :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2

private def points : Fin 6 → XYZ :=
  ![(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,1),(2,1,-1)]

private def rectangle (i j : Fin 10) : Option ℚ :=
  if i < 5 ∧ 5 ≤ j ∧ (i ≠ 4 ∨ j ≠ 9) then
    let x := points ⟨i.val % 5,by omega⟩
    let y := points ⟨j.val % 5,by omega⟩
    some (square x (y.1+3,y.2.1-2,y.2.2+1))
  else none

private def block : Instruction (Fin 10) := ⟨4,9,⟨0,1,2,3⟩,⟨5,6,7,8⟩⟩

#guard block.ready rectangle
#guard block.step rectangle 4 9 == some 14
#guard block.step rectangle 9 4 == some 14
#guard block.step rectangle 0 1 == none
#guard block.step rectangle 5 6 == none

private def obs (i j : Fin 6) : Option ℚ :=
  if i ≠ j ∧ 4 ≤ i ∧ 4 ≤ j then none else some (square (points i) (points j))

private def forced : Move (Fin 6) := .block ⟨4,5,⟨0,1,2,3⟩,⟨0,1,2,3⟩⟩
private def pin : Move (Fin 6) := .pin 4 5 ⟨0,1,2⟩ ⟨0,2,3⟩
private def fork (d : ℚ) : Move (Fin 6) := .fork 4 5 ⟨0,1,2⟩ d
private def wrong : Observations (Fin 6) := fun i j =>
  if i = 5 ∧ j = 4 then some 1 else obs i j

#guard (Move.apply obs forced).1 4 5 == some 5
#guard (Move.apply obs pin).1 4 5 == some 5
#guard (Move.apply obs (fork 1)).1 4 5 == some 1
#guard ((Move.apply obs (fork 1)).2.bind (fun O => O 4 5)) == some 5
#guard (Move.apply obs (fork 2)).1 4 5 == none
#guard (Move.apply obs (fork 2)).2.isNone
#guard (Move.apply wrong forced).1 5 4 == some 1
#guard (solveM [] [forced] obs).out
#guard (solveM [] [pin] obs).out
#guard (solveM [] [fork 1] obs).out
#guard (solveM [] [fork 2,forced] obs).out
#guard !(solveM [] [forced] wrong).out
#guard !(solveM [.dot 4 5 4 (.exactly 1)] [fork 1] obs).out
#guard (solveM [.dot 4 5 4 (.exactly 5)] [fork 1] obs).out

private def drop3 (i : Fin 5) : Fin 6 := ⟨if i.val < 3 then i.val else i.val+1,by split <;> omega⟩
private def small (i j : Fin 5) := obs (drop3 i) (drop3 j)
private def accepts (d : ℚ) :=
  (solveM [.dot 3 4 3 (.exactly d)] [.fork 3 4 ⟨0,1,2⟩ 1] small).out

#guard accepts 1
#guard accepts 5
#guard !(accepts 3)

end TetraStereo.Combinatorics.UniversalStereo.Path.Replay
