import TetraStereo.Combinatorics.UniversalPlaneSolve
import TetraStereo.Combinatorics.UniversalAtlasReal

/-!
# Solving the five-site irrational completion by the three measured rows

The observed rows admit exactly two missing squared distances, 3 ± 2√2.
The first two unit axes span the anchor plane. The final two sites project
to the origin with height magnitudes 1 and √2. Their signed volumes have
the same sign precisely on the shorter branch.

The theorem uses the older decision theorem without evaluating elimination.
The executable guards below run the new solver on the raw observations.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Replay
open Atlas.IrrationalRows

theorem accepted_without_packet : (solveM O []).out = true ∧
    ∀ o : Label, ¬ ∃ w, (Atlas.packetM o [] O w).out = true :=
  ⟨(same_decision O []).trans acceptance.1,acceptance.2⟩

assert_kernel_only accepted_without_packet

def shorter : Constraint Label := .dot 3 4 3 {upper := some 3, openRight := true}
def longer : Constraint Label := .dot 3 4 3 (.above 3)
def exactThree : Constraint Label := .dot 3 4 3 (.exactly 3)

def hands (s t : Sense) : List (Constraint Label) := [.hand 0 1 2 3 s,.hand 0 1 2 4 t]

def close : Constraint Label := .bond 3 4 (.closed 0 1)
def far : Constraint Label := .nonbond 3 4 (.closed 2 3)

/-- Each row pairs requests with an expected verdict, visible rank and
arithmetic-RAM step count. The dot bounds measure squared distance. In
contrast, `close` and `far` bound ordinary lengths. -/
def examples : List (List (Constraint Label) × (Bool × ℕ × ℕ)) :=
  [([],true,0,36913),
   ([shorter],true,2,37543),
   ([longer],true,2,37543),
   ([exactThree],false,2,37543),
   ([shorter,longer],false,2,38155),
   ([close],true,0,37000),
   ([far],true,0,37000),
   ([close,far],false,0,37087),
   -- Same orientation forces the short branch for either overall sign.
   (shorter :: hands .positive .positive,true,2,39155),
   (longer :: hands .positive .positive,false,2,39155),
   (shorter :: hands .negative .negative,true,2,39155),
   (longer :: hands .negative .negative,false,2,39155),
   -- Opposite orientations force the long branch.
   (shorter :: hands .positive .negative,false,2,39155),
   (longer :: hands .positive .negative,true,2,39155),
   (shorter :: hands .negative .positive,false,2,39155),
   (longer :: hands .negative .positive,true,2,39155),
   -- Length contraction leaves one visible representative for both hands.
   (close :: hands .positive .positive,true,1,38158),
   (close :: hands .positive .negative,false,1,38158),
   (far :: hands .positive .positive,false,1,38158),
   (far :: hands .positive .negative,true,1,38158)]

-- Check the actual route after the observations have been mirrored.
#guard examples.all fun t => (probeM (Atlas.mirror O) t.1).out.isNone
#guard ((chooseM (List.finRange 5) (Atlas.mirror O)).out.map fun F =>
  (F.a,F.b,F.c)) == some (0,1,2)

/-- Each record gives the Boolean answer, the number of visible
representatives after contraction, and the exact arithmetic-RAM charge.
Refuse to launch this replay if a change would route it through elimination. -/
def replay (cs : List (Constraint Label)) : Option (Bool × ℕ × ℕ) := do
  let obs := Atlas.mirror O
  let xs := List.finRange 5
  let F ← (chooseM xs obs).out
  guard (probeM obs cs).out.isNone
  let result := solveM O cs
  return (result.out,F.rank xs obs cs,result.steps)

#guard examples.all fun t => replay t.1 == some t.2

end TetraStereo.Combinatorics.UniversalStereo.Plane.Replay
