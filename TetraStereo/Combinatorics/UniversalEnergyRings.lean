import TetraStereo.Combinatorics.UniversalShapeMeter
import TetraStereo.Combinatorics.UniversalMeterStereo
import TetraStereo.Combinatorics.UniversalEnergyMeter

/-!
# Metered energy decisions for labelled spatial constraints

A hard list constrains every competitor. A separate target list selects
the centre, or all points inside a requested barrier. Auxiliary variables
for the potential never enter the shape coordinates. The optional triple
(a,b,c) selects the four-entry presentation about the angle b–a–c.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Rings

open HexagonCage.Runtime Work UniversalStereo

variable {I : Type}

abbrev Chart (I : Type) := Option (I × I × I)

def entries (atoms : List I) : Chart I → List (Expr (UniversalStereo.Coord I))
  | none => shape atoms
  | some (a,b,c) => shape4 atoms a b c

def entriesM (atoms : List I) (chart : Chart I) : Meter (List (Expr (UniversalStereo.Coord I))) :=
  (unitOp chart).next fun
    | none => shapeM atoms
    | some (a,b,c) => shape4M atoms a b c

def entriesCost (n : ℕ) : Chart I → ℕ
  | none => shapeCost n + 2
  | some _ => shape4Cost n + 2

@[simp] theorem entriesM_out (atoms : List I) (chart : Chart I) :
    (entriesM atoms chart).out = entries atoms chart := by
  rcases chart with _|⟨a,b,c⟩
  · exact shapeM_out atoms
  exact shape4M_out atoms a b c

theorem entriesM_steps (atoms : List I) (chart : Chart I) :
    (entriesM atoms chart).steps = entriesCost atoms.length chart := by
  rcases chart with _|⟨a,b,c⟩ <;>
    simp only [entriesM,entriesCost,Meter.next,unitOp,shapeM_steps,shape4M_steps] <;> omega

def admissible (cs : List (Constraint I)) (p : Potential (UniversalStereo.Coord I)) (x : UniversalStereo.Coord I → ℝ) : Prop :=
  Realizes cs (decode x) ∧ p.Defined x

def wanted (ts : List (Constraint I)) (x : UniversalStereo.Coord I → ℝ) : Prop := Realizes ts (decode x)

variable [DecidableEq I] (atoms : List I) (cs ts : List (Constraint I))
  (p : Potential (UniversalStereo.Coord I)) (chart : Chart I) (q : Request)

/-- Generate coordinate names, the shape expressions and both spatial
formulas before lifting the algebraic potential into the decision. -/
def solveM : Meter Bool :=
  ((stereoVarsM atoms).both (entriesM atoms chart) Prod.mk).both
    ((stereoCompileM atoms cs).both (stereoCompileM atoms ts) Prod.mk) Prod.mk
  |>.next fun s => evaluateM s.2.1 s.2.2 p s.1.2 q s.1.1

def solve : Bool :=
  (problem (UniversalStereo.compile atoms cs) (UniversalStereo.compile atoms ts) p (entries atoms chart) q
    (UniversalStereo.coordinates atoms)).run

def solveCost : ℕ :=
  1 + atoms.length * 11 + entriesCost atoms.length chart +
    (stereoCompileM atoms cs).steps + (stereoCompileM atoms ts).steps + 4 +
    totalCost (UniversalStereo.compile atoms cs) (UniversalStereo.compile atoms ts) p (entries atoms chart) q
      (UniversalStereo.coordinates atoms)

@[simp] theorem solveM_out : (solveM atoms cs ts p chart q).out = solve atoms cs ts p chart q := by
  simp only [solveM,Meter.next,Meter.both,stereoVarsM_out,entriesM_out,stereoCompileM_out,
    evaluateM_out,solve]

theorem solveM_steps : (solveM atoms cs ts p chart q).steps =
    solveCost atoms cs ts p chart q := by
  simp only [solveM,Meter.next,Meter.both,stereoVarsM_out,stereoVarsM_steps,entriesM_out,
    entriesM_steps,stereoCompileM_out,evaluateM_steps,solveCost]
  omega

theorem solve_iff (full : ∀ i, i ∈ atoms) :
    solve atoms cs ts p chart q = true ↔
      Criterion (admissible cs p) (wanted ts) p.val (delta (entries atoms chart)) q := by
  rw [solve,problem_iff _ _ _ _ _ _ (UniversalStereo.covers_coordinates atoms full)]
  have h : allowed (UniversalStereo.compile atoms cs) p = admissible cs p := by
    funext x
    apply propext
    exact and_congr_left' (UniversalStereo.compile_iff atoms cs x full)
  have t : (fun x => (UniversalStereo.compile atoms ts).Holds x) = wanted ts := by
    funext x
    exact propext (UniversalStereo.compile_iff atoms ts x full)
  rw [h,t]

theorem solveM_spec (full : ∀ i, i ∈ atoms) :
    ((solveM atoms cs ts p chart q).out = true ↔
      Criterion (admissible cs p) (wanted ts) p.val (delta (entries atoms chart)) q) ∧
    (solveM atoms cs ts p chart q).steps = solveCost atoms cs ts p chart q :=
  ⟨by rw [solveM_out,solve_iff _ _ _ _ _ _ full],solveM_steps ..⟩

assert_kernel_only entriesM_out
assert_kernel_only entriesM_steps
assert_kernel_only solveM_out
assert_kernel_only solveM_steps
assert_kernel_only solve_iff
assert_kernel_only solveM_spec

end TetraStereo.Combinatorics.Universal.Energy.Rings
