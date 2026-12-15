import TetraStereo.Combinatorics.UniversalEnergyJoinWalk

/-!
# Sparse reachability and packing replays

Even the zero-dimensional case has one potential gate per frame.
The two-frame tests exercise elimination of both gates, then the
one-dimensional tests add endpoint and domain equalities.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.JoinWalkReplay

private def zero : Potential Empty := .poly 0
private def noneAt : Empty → ℚ := Empty.elim

#guard (reachJoinM .top zero 0 [] 1 noneAt noneAt 1).out
#guard !(reachJoinM .bot zero 0 [] 1 noneAt noneAt 1).out
#guard (packJoinM .top zero 0 [] 1 1).out
#guard !(packJoinM .top zero 0 [] 1 2).out

private def fixed : Formula Unit := .eq (.var ()) 0
private def flat : Potential Unit := .poly 0

#guard (reachJoinM fixed flat 0 [()] 1 (fun _ => 0) (fun _ => 0) 1).out
#guard !(reachJoinM fixed flat 0 [()] 1 (fun _ => 0) (fun _ => 1) 1).out
#guard !(packJoinM fixed flat 0 [()] 1 2).out

-- Separation exactly twice the radius forbids the step.
#guard (reachJoinM .top flat 0 [()] 1 (fun _ => 0) (fun _ => 1) 1).out
#guard !(reachJoinM .top flat 0 [()] (1/2) (fun _ => 0) (fun _ => 1) 1).out

private def z : Expr Unit := .var ()
private def islands : Formula Unit :=
  .or (.and (.le (.rat (-1)) z) (.le z 1)) (.and (.le 3 z) (.le z 4))

-- A walk of centres is a metric test at a supplied scale. In particular,
-- a large enough scale jumps the gap, even though no continuous path does.
#guard (reachJoinM islands flat 0 [()] 1 (fun _ => 0) (fun _ => 1) 1).out
#guard !(reachJoinM islands flat 0 [()] 1 (fun _ => 1) (fun _ => 3) 1).out
#guard (reachJoinM islands flat 0 [()] 2 (fun _ => 1) (fun _ => 3) 1).out
#guard !(reachJoinM islands flat 0 [()] 2 (fun _ => 1) (fun _ => 2) 1).out
#guard (packJoinM islands flat 0 [()] 1 1).out

-- Exact primitive costs under the arithmetic RAM accounting.
#guard (reachJoinM islands flat 0 [()] 1 (fun _ => 1) (fun _ => 3) 1).steps == 1786
#guard (packJoinM islands flat 0 [()] 1 1).steps == 42876
#guard (packJoinM fixed flat 0 [()] 1 2).steps == 1626

end TetraStereo.Combinatorics.Universal.Energy.JoinWalkReplay
