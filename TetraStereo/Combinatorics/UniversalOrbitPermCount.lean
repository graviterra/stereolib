import TetraStereo.Combinatorics.UniversalOrbitPermCountTrim
import TetraStereo.Combinatorics.UniversalOrbitPermFormula
import TetraStereo.Combinatorics.UniversalOrbitCatalogue

/-!
# End-to-end arithmetic cost of the marked orbit census

Construct the coordinate list and component census once. The first
scan tests every component for shape change. A moving component ends
the computation before any symmetry enumeration. The finite branch
builds one shared comparison formula, partitions the census by the
permitted symmetry and counts its surviving representatives.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit

open HexagonCage.Runtime Work Cell UniversalStereo Cardinal

variable {I : Type} [DecidableEq I]
  (m : Marking I) (reflect : Bool) (atoms : List I) (f : Formula (XYZ I))

def partitionM (xs : List (XYZ I)) (rs : List (Record (XYZ I))) :=
  ((copiesM xs).both (compareFM atoms m reflect) Prod.mk).next fun p =>
    trimM (fun r s => pairTestM p.2 r s p.1) rs

def partitionCost :=
  let xs := coordinates atoms
  let R := compareF atoms m reflect
  copiesCost xs.length + compareCost atoms m reflect + 1 +
    trimCost (pairTest xs R) (fun r s => pairTestCost R r s xs) (census xs f) + 1

@[simp] theorem partitionM_out :
    (partitionM m reflect atoms (coordinates atoms) (census (coordinates atoms) f)).out =
      representatives m reflect atoms f := by
  simp only [partitionM,Meter.next,Meter.both,copiesM_out,compareFM_out,
    trimM_out,pairTestM_out,representatives]

theorem partitionM_steps :
    (partitionM m reflect atoms (coordinates atoms) (census (coordinates atoms) f)).steps =
      partitionCost m reflect atoms f := by
  simp only [partitionM,Meter.next,Meter.both,copiesM_out,copiesM_steps,compareFM_out,
    compareFM_steps,trimM_steps,pairTestM_out,pairTestM_steps,partitionCost]

def fixedM (xs : List (XYZ I)) (rs : List (Record (XYZ I))) :=
  (distancesM atoms).next fun es =>
    forAll rs fun r => (alternativeM xs f r es).localOp Option.isNone

def fixedCost :=
  let xs := coordinates atoms
  distancesCost atoms.length +
    cells (census xs f) (fun r => alternativeCost xs f r (distances atoms) + 1) + 1

@[simp] theorem fixedM_out :
    (fixedM atoms f (coordinates atoms) (census (coordinates atoms) f)).out = fixed atoms f := by
  simp only [fixedM,Meter.next,distancesM_out,forAll,Meter.localOp,alternativeM_out,fixed,flex]

theorem fixedM_steps :
    (fixedM atoms f (coordinates atoms) (census (coordinates atoms) f)).steps =
      fixedCost atoms f := by
  simp only [fixedM,Meter.next,distancesM_out,distancesM_steps,forAll,Meter.localOp,
    alternativeM_steps,fixedCost]

def countM : Meter (Option ℕ) :=
  (stereoVarsM atoms).next fun xs =>
    (censusM xs f).next fun rs =>
      (fixedM atoms f xs rs).next fun ok =>
        if ok then
          ((partitionM m reflect atoms xs rs).next Cover.countM).localOp some
        else unitOp none

def countCost :=
  1 + atoms.length * 11 + (censusCost (coordinates atoms) f +
    (fixedCost atoms f + (if fixed atoms f then
      partitionCost m reflect atoms f + ((representatives m reflect atoms f).length + 1) + 1 + 1
      else 1) + 1) + 1) + 1

@[simp] theorem countM_out : (countM m reflect atoms f).out = count m reflect atoms f := by
  simp only [countM,Meter.next,stereoVarsM_out,censusM_out,fixedM_out,count]
  split <;> simp only [Meter.localOp,partitionM_out,Cover.countM_out,unitOp]

theorem countM_steps : (countM m reflect atoms f).steps = countCost m reflect atoms f := by
  simp only [countM,Meter.next,stereoVarsM_out,stereoVarsM_steps,censusM_out,censusM_steps,
    fixedM_out,fixedM_steps,countCost]
  split <;> simp only [Meter.localOp,partitionM_steps,partitionM_out,
    Cover.countM_steps,unitOp]

theorem countM_spec [Fintype I] (full : ∀ i, i ∈ atoms) :
    (#(orbit m reflect '' domain f) = match (countM m reflect atoms f).out with
      | some n => (n : Cardinal)
      | none => 𝔠) ∧
    (countM m reflect atoms f).steps = countCost m reflect atoms f :=
  ⟨by rw [countM_out]; exact count_spec m reflect full f,countM_steps ..⟩

assert_kernel_only partitionM_out
assert_kernel_only partitionM_steps
assert_kernel_only fixedM_out
assert_kernel_only fixedM_steps
assert_kernel_only countM_out
assert_kernel_only countM_steps
assert_kernel_only countM_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit
