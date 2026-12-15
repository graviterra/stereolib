import TetraStereo.Combinatorics.UniversalHingeClosed

/-!
# Decision and witness checking without a variable for any bridge atom

The output of the reduction contains a strict triangle test and a
squared-distance band for each bridge, followed by arbitrary original
constraints on the junctions. Exact angles are admissible. The RAM
cost includes creating the new list and appending the old list.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Linkage
open HexagonCage.Runtime UniversalStereo Work
variable {I : Type} (atoms : List I) (E : List (Linkage I)) (cs : List (Constraint I))

def emitM := concatMap E (fun e => unitOp e.tests)
def prepareM := append (emitM E) (unitOp cs)

theorem emitM_length : (emitM E).out.length = 2 * E.length := by
  change (E.flatMap tests).length = _
  induction E with
  | nil => simp
  | cons e E h =>
    rw [List.flatMap_cons,List.length_append,h,List.length_cons]
    change 2 + _ = _
    omega

@[simp] theorem prepareM_out : (prepareM E cs).out = E.flatMap tests ++ cs := rfl

theorem prepareM_steps : (prepareM E cs).steps = 6 * E.length + 3 := by
  have steps : (emitM E).steps = 1 + E.length * 4 := by
    change cells E (fun _ => 3) = _
    rw [cells_const]
    rfl
  simp only [prepareM,append,steps,emitM_length,unitOp]
  omega

variable [DecidableEq I]

def decideM := (prepareM E cs).next (stereoSolveM atoms)
def witnessM (q : UniversalStereo.Coord I → ℚ) :=
  (prepareM E cs).next (fun ds => stereoCheckM atoms ds q)

theorem decideM_steps : (decideM atoms E cs).steps = 6 * E.length + 4 +
    (stereoSolveM atoms (E.flatMap tests ++ cs)).steps := by
  simp only [decideM,Meter.next,prepareM_out,prepareM_steps]
  omega

theorem witnessM_steps (q : UniversalStereo.Coord I → ℚ) :
    (witnessM atoms E cs q).steps = 6 * E.length + 4 +
      (stereoCheckM atoms (E.flatMap tests ++ cs) q).steps := by
  simp only [witnessM,Meter.next,prepareM_out,prepareM_steps]
  omega

variable [Fintype I]

theorem decideM_iff (full : ∀ i, i ∈ atoms) :
    (decideM atoms E cs).out = true ↔ ∃ p ∈ passes cs, Drawing E p := by
  simp only [decideM,Meter.next,prepareM_out,(stereoSolveM_spec atoms _ full).1,compile_iff]

theorem witnessM_iff (full : ∀ i, i ∈ atoms) (q : UniversalStereo.Coord I → ℚ) :
    (witnessM atoms E cs q).out = true ↔
      let p := decode (fun i => (q i : ℝ))
      p ∈ passes cs ∧ Drawing E p := by
  rw [witnessM,Meter.next,prepareM_out]
  exact (stereoCheckM_spec atoms _ q full).1.trans (compile_iff E cs _)

assert_kernel_only emitM_length
assert_kernel_only prepareM_steps
assert_kernel_only decideM_steps
assert_kernel_only witnessM_steps
assert_kernel_only decideM_iff
assert_kernel_only witnessM_iff

-- At a fixed span of one, unit arms give a cosine of 1/2.
def exampleBridge (b : Band) : Linkage (Fin 2) := ⟨0,1,1,b⟩
def sample (x : ℚ) (i : UniversalStereo.Coord (Fin 2)) : ℚ :=
  if i.1 = 1 ∧ i.2 = 0 then x else 0
def tryAngle (x : ℚ) (b : Band) :=
  (witnessM [0,1] [exampleBridge b] [] (sample x)).out

#guard tryAngle 1 (.exactly (1/2))
#guard !(tryAngle 1 (.above (1/2)))
#guard !(tryAngle 2 (.exactly (-1)))
#guard !(tryAngle 0 (.exactly 1))
#guard tryAngle (3/2) (.exactly (-1/8))
#guard !(witnessM [0,1] [exampleBridge (.exactly (1/2)),
  exampleBridge (.above (1/2))] [] (sample 1)).out
end TetraStereo.Combinatorics.Universal.Hinge.Linkage
