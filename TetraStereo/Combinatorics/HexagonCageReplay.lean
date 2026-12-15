import TetraStereo.Combinatorics.HexagonCageAlgorithm

/-!
# Executable cross-checks against the saved inputs

These guards exercise the compiled arithmetic and cover traversal.
They are regression tests. The universal correctness proofs are
independent of the evaluator and import none of these examples.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Replay

def check (n : ℕ) (edges : List (Fin n × Fin n)) (hands : List (Hand (Fin n))) (cap : Bool) :
    Option Bool :=
  run (fun i j => (i,j) ∈ edges ∨ (j,i) ∈ edges) (List.finRange n) hands cap

def twoTwoTwo : List (Fin 8 × Fin 8) :=
  [(7,0),(0,5),(5,2),(7,1),(1,6),(6,2),(7,3),(3,4),(4,2)]

#guard check 8 twoTwoTwo [] false == some true
#guard check 8 twoTwoTwo [] true == some true
#guard check 3 [(0,1),(1,2),(2,0)] [] false == some false
#guard check 6 [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] [] false == none

def threeThreeOne : List (Fin 9 × Fin 9) :=
  [(0,7),(7,1),(0,4),(4,2),(2,5),(5,1),(0,6),(6,3),(3,8),(8,1)]

#guard check 9 threeThreeOne [] false == some true
#guard check 9 threeThreeOne [] true == some false

/-- The second link writes the same destination ring in reverse order.
The last placement alone cannot certify incompatible earlier choices. -/
def repeated : Plan (Fin 9) :=
  ⟨.two ⟨7,0,4,2,5,1⟩ 6 3 8,[.two ⟨7,1,5,2,4,0⟩ 8 3 6]⟩

def repeatCheck (bits : Ring (Fin 9) → Bool) :=
  acceptsWord (fun i j => (i,j) ∈ threeThreeOne ∨ (j,i) ∈ threeThreeOne)
    repeated [] bits

#guard repeatCheck (fun _ => false)
#guard !(repeatCheck (fun r => r.a == 0 && r.c == 3))

end TetraStereo.Combinatorics.HexagonCage.Replay
