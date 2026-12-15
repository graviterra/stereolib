import TetraStereo.Combinatorics.UniversalChoiceStressRows
import TetraStereo.Combinatorics.UniversalChoiceStressSchur

/-!
# Executable checks on a six-cycle with unit bonds and squared two-step distance 3

The same signed Laplacian has a transparent four-row certificate and a
three-pivot factorization. The first three rows say that all opposite
pairs have the same midpoint. The fourth is an alternating sum.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Stress.SixCycle

def edges : Fin 6 ⊕ Fin 6 → Fin 6 × Fin 6 :=
  Sum.elim (fun i => (i,i+1)) (fun i => (i,i+2))

def signed (q : ℚ) := weights (B := Fin 6) (C := Fin 6) (fun _ => 1) (fun _ => q)

def multipliers (i : Fin 4) : ℚ := if i = 3 then 2 else 1

def relations (i : Fin 4) (k : Fin 6) : ℚ :=
  if i = 3 then (if k.val % 2 = 0 then 1 else -1)
  else if k.val % 3 = i.val then 1
  else if k.val % 3 = (i.val+1) % 3 then -1
  else 0

def verifyPivots (xs : List (Fin 6)) :=
  let f := pivots (laplacian (signed 3) edges) xs
  check (signed 3) edges (diagonal f) (rows f)

#guard check (signed 3) edges multipliers relations
#guard verifyPivots [5,4,3]
#guard !(verifyPivots [5,4])
#guard !(verifyPivots [5,4,3,2])
#guard !(check (signed (8/3)) edges multipliers relations)
#guard !(check (signed 3) edges (fun _ => 1) relations)

end TetraStereo.Combinatorics.Universal.Choice.Stress.SixCycle
