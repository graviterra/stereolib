import TetraStereo.Combinatorics.UniversalEnergyChecked

/-!
# Boundary cases of the full implementation

With no input coordinates the state space is a singleton. Every
occurrence of the constant potential still allocates its own gate.
The tests run both searches, the bounded walk and the cost computation.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Trial

def gate (a : ℚ) :=
  (Scale.feasibleM (α := Empty) .top (.poly 0) a Empty.elim).out

#guard ([-1,0,1] : List ℚ).map gate == [false,true,true]

def emptyVars (D : Formula Empty) : Option Bool × ℕ :=
  let run := checkPathM D (.poly 0) 0 [] (fun i => nomatch i) Empty.elim Empty.elim
  (run.out,run.steps)

#guard emptyVars .top == (some true,23133)
#guard emptyVars .bot == (some false,5858)

end TetraStereo.Combinatorics.Universal.Energy.Trial
