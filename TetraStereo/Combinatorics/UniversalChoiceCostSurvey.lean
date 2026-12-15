import TetraStereo.Combinatorics.UniversalChoiceSpectrum
import TetraStereo.Combinatorics.UniversalChoiceMeterInputs
import TetraStereo.Combinatorics.UniversalChoiceCostCensus

/-! # Full arithmetic RAM bound for the labelled shape count

The mixed compiler and the distance list are built once. Every path
component receives a separate search for a second point with a changed
distance. Both final scans of the resulting list are charged, even if
the first record already witnesses infinitely many shapes.
-/

namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonCage.Runtime Work Cell UniversalStereo Cardinal

variable {I : Type} (atoms : List I)

def distancesM :=
  concatMap atoms fun i => emit atoms fun j => unitOp (pairSquare i j)

def distancesCost (n : ℕ) := loop n (loop n 1 + n)

@[simp] theorem distancesM_out : (distancesM atoms).out = distances atoms := by
  simp [distancesM,concatMap,emit,unitOp,distances,List.product,List.map_flatMap,Function.comp_def]

theorem distancesM_steps : (distancesM atoms).steps = distancesCost atoms.length := by
  simp only [distancesM,concatMap,emit,unitOp,List.length_map,cells_const,distancesCost]

variable [DecidableEq I] (cs : List (Constraint I))

def familiesM :=
  ((stereoVarsM atoms).both (stereoCompileM atoms cs) Prod.mk).next fun z =>
    censusM z.1 z.2

def familiesCost :=
  1 + atoms.length * 11 + stereoCompileCost atoms.length cs.length + 1 +
    censusCost (coordinates atoms) (compile atoms cs) + 1

@[simp] theorem familiesM_out : (familiesM atoms cs).out = families atoms cs := by
  simp only [familiesM,Meter.both,Meter.next,stereoVarsM_out,stereoCompileM_out,
    censusM_out,families]

theorem familiesM_bound : (familiesM atoms cs).steps ≤ familiesCost atoms cs := by
  simp only [familiesM,Meter.both,Meter.next,stereoVarsM_out,stereoCompileM_out,
    stereoVarsM_steps,censusM_steps,familiesCost]
  gcongr
  exact stereoCompileM_bound atoms cs

def surveyM :=
  ((stereoVarsM atoms).both (stereoCompileM atoms cs) Prod.mk).next fun z =>
    ((censusM z.1 z.2).both (distancesM atoms) Prod.mk).next fun pair =>
      emit pair.1 fun r => (alternativeM z.1 z.2 r pair.2).localOp (Prod.mk r)

def surveyCost :=
  let qs := coordinates atoms
  let f := compile atoms cs
  let es := distances atoms
  familiesCost atoms cs + distancesCost atoms.length +
    cells (families atoms cs) (fun r => alternativeCost qs f r es + 1) + 2

@[simp] theorem surveyM_out : (surveyM atoms cs).out = survey atoms cs := by
  simp only [surveyM,Meter.both,Meter.next,stereoVarsM_out,stereoCompileM_out,censusM_out,
    distancesM_out,emit,Meter.localOp,alternativeM_out,survey,families,flex]

theorem surveyM_bound : (surveyM atoms cs).steps ≤ surveyCost atoms cs := by
  have h := stereoCompileM_bound atoms cs
  simp only [surveyM,Meter.both,Meter.next,stereoVarsM_out,stereoCompileM_out,
    stereoVarsM_steps,censusM_steps,censusM_out,distancesM_steps,distancesM_out,
    emit,Meter.localOp,alternativeM_steps,surveyCost,familiesCost,families]
  omega

def countShapesM :=
  (surveyM atoms cs).next fun rows =>
    (forAll rows (fun z => unitOp z.2.isNone)).both (Cover.countM rows)
      (fun fixed n => if fixed then some n else none)

def countShapesCost :=
  let k := (families atoms cs).length
  surveyCost atoms cs + (loop k 1 + (k + 1) + 1) + 1

@[simp] theorem countShapesM_out : (countShapesM atoms cs).out = countShapes atoms cs := by
  simp only [countShapesM,Meter.next,surveyM_out,Meter.both,forAll,unitOp,
    Cover.countM_out,countShapes]

theorem countShapesM_bound :
    (countShapesM atoms cs).steps ≤ countShapesCost atoms cs := by
  simp only [countShapesM,Meter.next,surveyM_out,Meter.both,forAll,unitOp,cells_const,
    Cover.countM_steps,countShapesCost,survey,List.length_map]
  gcongr
  exact surveyM_bound atoms cs

theorem countShapesM_spec [Fintype I] (full : ∀ i, i ∈ atoms) :
    let m := countShapesM atoms cs
    (#(spectrum atoms cs) = match m.out with
      | some n => (n : Cardinal)
      | none => 𝔠) ∧ m.steps ≤ countShapesCost atoms cs := by
  simp only [countShapesM_out]
  exact ⟨countShapes_spec full cs,countShapesM_bound atoms cs⟩

assert_kernel_only distancesM_out
assert_kernel_only distancesM_steps
assert_kernel_only familiesM_out
assert_kernel_only familiesM_bound
assert_kernel_only surveyM_out
assert_kernel_only surveyM_bound
assert_kernel_only countShapesM_out
assert_kernel_only countShapesM_bound
assert_kernel_only countShapesM_spec

end TetraStereo.Combinatorics.Universal.Choice
