import TetraStereo.Combinatorics.UniversalAtlasSolve

/-!
# A missing unordered distance recovered by the fast branch

The six labels denote the origin, the three unit coordinate vectors,
(1,1,1) and (2,2,2). Only the first four rows of squared distances
are supplied. Neither direction of the last pair can be read even
after mirroring. The three independent pivots determine that entry.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Missing

def rows : Observations (Fin 6) := fun i j =>
  let data : Fin 4 → Fin 6 → ℚ :=
    ![![0,1,1,1,3,12], ![1,0,2,2,2,9], ![1,2,0,2,2,9], ![1,2,2,0,2,9]]
  if h : i.val < 4 then some (data ⟨i.val,h⟩ j) else none

theorem unobserved : mirror rows 4 5 = none ∧ mirror rows 5 4 = none := ⟨rfl,rfl⟩

#guard (availableM 0 (mirror rows)).out
#guard (List.range 4).map (Adaptive.ask (List.finRange 6) 0 (zeroFill (mirror rows))) ==
  [0,1,2,3]
#guard atPair (tableM 0 (zeroFill (mirror rows))).out 4 5 == 3

/-- The dot product of a displacement with itself is its squared length. -/
def check (q : ℚ) := solveM rows [.dot 4 5 4 (.exactly q)]

#guard (check 3).out
#guard !(check 4).out
#guard (check 3).steps ≤ fastCost 6 1 + 2
#guard (check 4).steps ≤ fastCost 6 1 + 2

assert_kernel_only unobserved
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Missing
