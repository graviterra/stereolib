import TetraStereo.Combinatorics.UniversalOrbitGeometryMirror
import TetraStereo.Combinatorics.UniversalOrbitPermFormula

/-!
# Cost of the five mirror outcome predicates

Each request constructs one mirror comparison. The requested branch
alone is compiled. Path tests on the unrestricted and chiral domains
are separate invocations. Every projected endpoint and every use of
a coordinate in two roles is accounted for.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
open HexagonCage.Runtime Work Energy.Scale UniversalStereo

variable {α I : Type}

section Predicates
variable [DecidableEq α] (xs : List α) (g : Formula (α ⊕ α)) (f : Formula α)

def selfFM := renameFM (Sum.elim id id) g

omit [DecidableEq α] in
theorem selfFM_out : (selfFM g).out = selfF g := renameFM_out _ _

omit [DecidableEq α] in
theorem selfFM_steps : (selfFM g).steps = formulaNodes g := renameFM_steps _ _

def projectFM := (unitOp xs.head?).next fun
  | none => selfFM g
  | some i => someFM xs i g

def projectCost := 1 + (match xs with
  | [] => formulaNodes g
  | _::_ => someCost xs g) + 1

theorem projectFM_out : (projectFM xs g).out = projectF xs g := by
  cases xs <;> simp [projectFM,projectF,Meter.next,unitOp,selfFM_out]

theorem projectFM_steps : (projectFM xs g).steps = projectCost xs g := by
  cases xs <;> simp [projectFM,projectCost,Meter.next,unitOp,selfFM_steps,someFM_steps]

def pathFM : Meter (Formula (α ⊕ α)) := (unitOp xs.head?).next fun
  | none => renameFM Sum.inl f
  | some i => reachableM xs f i

def pathCost := 1 + (match xs with
  | [] => formulaNodes f
  | i::_ => reachableCost xs f i) + 1

theorem pathFM_out : (pathFM xs f).out = pathF xs f := by
  cases xs <;> simp [pathFM,pathF,Meter.next,unitOp]

theorem pathFM_steps : (pathFM xs f).steps = pathCost xs f := by
  cases xs <;> simp [pathFM,pathCost,Meter.next,unitOp,renameFM_steps,reachableM_steps]

def availableFM :=
  ((renameFM Sum.inl f).localOp g.and).next (projectFM xs)

def availableCost := formulaNodes f + 1 + projectCost xs (g.and (f.rename Sum.inl)) + 1

theorem availableFM_out : (availableFM xs g f).out = availableF xs g f := by
  simp only [availableFM,availableF,Meter.localOp,Meter.next,renameFM_out,projectFM_out]

theorem availableFM_steps : (availableFM xs g f).steps = availableCost xs g f := by
  simp only [availableFM,availableCost,Meter.localOp,Meter.next,renameFM_out,
    renameFM_steps,projectFM_steps]

def linkedFM := ((pathFM xs f).localOp g.and).next (projectFM xs)

def linkedCost := pathCost xs f + 1 + projectCost xs (g.and (pathF xs f)) + 1

theorem linkedFM_out : (linkedFM xs g f).out = linkedF xs g f := by
  simp only [linkedFM,linkedF,Meter.localOp,Meter.next,pathFM_out,projectFM_out]

theorem linkedFM_steps : (linkedFM xs g f).steps = linkedCost xs g f := by
  simp only [linkedFM,linkedCost,Meter.localOp,Meter.next,pathFM_out,pathFM_steps,projectFM_steps]

def bypassFM :=
  (((selfFM g).localOp Formula.not).localOp f.and).next (linkedFM xs g)

def bypassCost := formulaNodes g + 1 + 1 + linkedCost xs g (f.and (selfF g).not) + 1

theorem bypassFM_out : (bypassFM xs g f).out = bypassF xs g f := by
  simp only [bypassFM,bypassF,Meter.localOp,Meter.next,selfFM_out,linkedFM_out]

theorem bypassFM_steps : (bypassFM xs g f).steps = bypassCost xs g f := by
  simp only [bypassFM,bypassCost,Meter.localOp,Meter.next,selfFM_steps,selfFM_out,linkedFM_steps]

def statusFM (s : Outcome) :=
  (unitOp s).next fun
    | .achiral => selfFM g
    | .unpaired => ((selfFM g).localOp Formula.not).both
        ((availableFM xs g f).localOp Formula.not) Formula.and
    | .separate => ((selfFM g).localOp Formula.not).both
        ((availableFM xs g f).both ((linkedFM xs g f).localOp Formula.not) Formula.and)
        Formula.and
    | .forced => ((selfFM g).localOp Formula.not).both
        ((linkedFM xs g f).both ((bypassFM xs g f).localOp Formula.not) Formula.and)
        Formula.and
    | .bypass => bypassFM xs g f

def statusCost (s : Outcome) :=
  1 + (match s with
    | .achiral => formulaNodes g
    | .unpaired => formulaNodes g + 1 + (availableCost xs g f + 1) + 1
    | .separate => formulaNodes g + 1 + (availableCost xs g f + (linkedCost xs g f + 1) + 1) + 1
    | .forced => formulaNodes g + 1 + (linkedCost xs g f + (bypassCost xs g f + 1) + 1) + 1
    | .bypass => bypassCost xs g f) + 1

theorem statusFM_out (s : Outcome) : (statusFM xs g f s).out = statusF xs g f s := by
  cases s <;> simp only [statusFM,statusF,unitOp,Meter.next,Meter.localOp,Meter.both,selfFM_out,
    availableFM_out,linkedFM_out,bypassFM_out]

theorem statusFM_steps (s : Outcome) : (statusFM xs g f s).steps = statusCost xs g f s := by
  cases s <;> simp only [statusFM,statusCost,unitOp,Meter.next,Meter.localOp,Meter.both,selfFM_steps,
    availableFM_steps,linkedFM_steps,bypassFM_steps]

assert_kernel_only selfFM_out
assert_kernel_only selfFM_steps
assert_kernel_only projectFM_out
assert_kernel_only projectFM_steps
assert_kernel_only pathFM_out
assert_kernel_only pathFM_steps
assert_kernel_only availableFM_out
assert_kernel_only availableFM_steps
assert_kernel_only linkedFM_out
assert_kernel_only linkedFM_steps
assert_kernel_only bypassFM_out
assert_kernel_only bypassFM_steps
assert_kernel_only statusFM_out
assert_kernel_only statusFM_steps
end Predicates

variable [DecidableEq I] (atoms : List I) (m : Marking I) (f : Formula (XYZ I)) (s : Outcome)

/-- Retain the coordinate list for the subsequent decision or witness computation. -/
def prepareM :=
  ((stereoVarsM atoms).both (mirrorFM atoms m) Prod.mk).next fun p =>
    (statusFM p.1 p.2 f s).localOp fun g => (p.1,f.and g)

def prepareCost :=
  1 + atoms.length * 11 + mirrorCost atoms m + 1 +
    (statusCost (coordinates atoms) (mirrorF atoms m) f s + 1) + 1

@[simp] theorem prepareM_out :
    (prepareM atoms m f s).out = (coordinates atoms,query atoms m f s) := by
  simp only [prepareM,Meter.next,Meter.localOp,Meter.both,stereoVarsM_out,mirrorFM_out,
    statusFM_out,query]

theorem prepareM_steps : (prepareM atoms m f s).steps = prepareCost atoms m f s := by
  simp only [prepareM,Meter.next,Meter.localOp,Meter.both,stereoVarsM_out,mirrorFM_out,
    stereoVarsM_steps,mirrorFM_steps,statusFM_steps,prepareCost]

assert_kernel_only prepareM_out
assert_kernel_only prepareM_steps

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
