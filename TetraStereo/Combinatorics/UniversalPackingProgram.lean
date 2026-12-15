import TetraStereo.Combinatorics.UniversalPackingNonacute

/-!
# Cost of emitting and running a reconstruction order

Input is an order (no sort or search charged) and a random-access graph.
The raw emitter is for validated orders. A row with more than three earlier
neighbors emits nothing. Use the checked interface for external input.
The independent-order hypothesis of Net.schedule precludes overflow.
The rational RAM emits an instruction per constrained atom. Each instruction
can also be read as a constant-size arithmetic circuit with square roots.
The noncomputable evaluator counts these real operations in a separate
model, with single-cell writes. It does not charge them as rational steps.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip HexagonCage.Runtime
variable {I : Type}

namespace Net
variable (G : Net I) [DecidableRel G.edge]

def rowM (i : I) (xs : List I) :=
  (select xs fun j => unitOp (decide (G.edge i j))).localOp fun ys =>
    (makeStep G.sq i ys).toList

def programM : List I → Meter (List (Step I))
  | [] => unitOp []
  | i::xs => append (G.rowM i xs) (programM xs)

@[simp] theorem programM_out (xs : List I) : (G.programM xs).out = G.rows xs := by
  induction xs with
  | nil => rfl
  | cons i xs h => simp only [programM,append,h,rows]; rfl

theorem rowM_steps (i : I) (xs : List I) : (G.rowM i xs).steps = loop xs.length 1 + 1 := by
  simp only [rowM,select,Meter.localOp,unitOp,cells_const]

theorem programM_steps (xs : List I) :
    (G.programM xs).steps = (xs.length+1)^2 + (G.rows xs).length := by
  induction xs with
  | nil => simp [programM,rows,unitOp]
  | cons i xs h =>
    rw [programM,append]
    simp only [h,rowM_steps,rows,List.length_append,List.length_cons,loop]
    have e : (G.rowM i xs).out = (makeStep G.sq i (G.earlier i xs)).toList := rfl
    rw [e]
    ring

theorem programM_bound (xs : List I) :
    (G.programM xs).steps ≤ xs.length^2 + 3*xs.length + 1 := by
  rw [programM_steps]
  nlinarith only [(G.rows_length xs).trans (Nat.sub_le _ _)]

end Net

noncomputable section
variable [DecidableEq I]

def sweepM (p : I → V) : List (Step I) → Meter (I → V)
  | [] => unitOp p
  | r::rs => (sweepM p rs).next fun q =>
    (unitOp (correct r q)).localOp (Function.update q r.site)

theorem sweepM_out (p : I → V) (rs : List (Step I)) :
    (sweepM p rs).out = sweep correct rs p := by
  induction rs <;> simp_all [sweepM,sweep,Meter.next,Meter.localOp,unitOp]

theorem sweepM_steps (p : I → V) (rs : List (Step I)) :
    (sweepM p rs).steps = 1 + 3 * rs.length := by
  induction rs <;> simp_all [sweepM,Meter.next,Meter.localOp,unitOp]
  omega

theorem Net.run (G : Net I) [DecidableRel G.edge] (xs : List I)
    (z : UniversalStereo.Coord I → ℚ) :
    let out := sweepM (UniversalStereo.decode fun i => (z i : ℝ)) (G.programM xs).out
    out.out = reconstruct (G.rows xs) z ∧ out.steps = 1 + 3*(G.rows xs).length := by
  simp only [Net.programM_out,sweepM_out,sweepM_steps,reconstruct,and_self]

assert_kernel_only Net.programM_out
assert_kernel_only Net.programM_steps
assert_kernel_only Net.programM_bound
assert_kernel_only sweepM_steps
assert_kernel_only Net.run
end
end TetraStereo.Combinatorics.Universal.Packing
