import TetraStereo.Combinatorics.UniversalMolClarFlowsKernel

/-! # Unordered local choices and additive costs

Repeated choices are allowed. Each row of the patch is read once.
The target is twice the sum of vertex weights.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

variable {n : ℕ}

def choices (l : List (Fin n)) :=
  l.flatMap fun j => (l.filter fun k => decide (j ≤ k)).map fun k => (j,k)

def fee (w : Fin n → ℕ) (e : Fin n × Fin n) := w e.1 + w e.2

def fees (w : Fin n → ℕ) (g : Patch (Fin n)) :=
  (List.finRange n).map fun i => (choices (g.right i)).map (fee w)

def target (w : Fin n → ℕ) := 2 * ((List.finRange n).map w).sum

def baseThree (j : Fin n) := (3 : ℕ) ^ j.val

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem checked50 : count (fees baseThree Patch50.G) (target (baseThree (n := 25))) = 90086 := by
  decide +kernel

assert_kernel_only checked50
end TetraStereo.Clar.Flows
