import TetraStereo.Combinatorics.FourResults

namespace TetraStereo.Four
open Finset
section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

/- These commands exercise the integer counter and the finite reference decoder.
   They add no axioms or assumptions to the mathematical result. -/
private def smokeInput (p j : ℕ) (i : ZMod 6) : Bool :=
  if i.val = j then !(decide (i.val % p = 0)) else decide (i.val % p = 0)

private def smoke (p : ℕ) :=
  (List.range 7).map fun j => answer {2,3} 1 (fourBits (smokeInput p j))

#eval smoke 2
#eval smoke 3
#guard smoke 2 == [2,2,2,2,2,2,2]
#guard smoke 3 == [3,3,3,3,3,3,3]

end
end TetraStereo.Four
