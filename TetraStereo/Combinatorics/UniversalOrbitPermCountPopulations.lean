import TetraStereo.Combinatorics.UniversalOrbitPermCount
import TetraStereo.Combinatorics.UniversalOrbitPermMirror
import TetraStereo.Combinatorics.UniversalOrbitPopulations

/-!
# Arithmetic RAM cost of mirror-pair and outcome populations

First compile the requested subdomain, then run the marked census on
that subdomain. Each phase pays for its own coordinate list and any
symmetry enumeration it performs. Population counts never subtract
infinite cardinalities.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit

open HexagonCage.Runtime Work UniversalStereo Cardinal Mirror

variable {I : Type} [DecidableEq I] (atoms : List I) (m : Marking I) (f : Formula (XYZ I))
  (s : Outcome)

def pairedFM :=
  ((stereoVarsM atoms).both (mirrorFM atoms m) Prod.mk).next fun p =>
    (((selfFM p.2).localOp Formula.not).both
      (availableFM p.1 p.2 f) Formula.and).localOp f.and

def pairedCost :=
  let g := mirrorF atoms m
  1 + atoms.length * 11 + mirrorCost atoms m + 1 +
    (formulaNodes g + 1 + availableCost (coordinates atoms) g f + 1 + 1) + 1

@[simp] theorem pairedFM_out : (pairedFM atoms m f).out = pairedF atoms m f := by
  simp only [pairedFM,Meter.next,Meter.both,Meter.localOp,stereoVarsM_out,mirrorFM_out,
    selfFM_out,availableFM_out,pairedF]

theorem pairedFM_steps : (pairedFM atoms m f).steps = pairedCost atoms m f := by
  simp only [pairedFM,Meter.next,Meter.both,Meter.localOp,stereoVarsM_out,mirrorFM_out,
    stereoVarsM_steps,mirrorFM_steps,selfFM_steps,availableFM_steps,pairedCost]

def countPairsM := (pairedFM atoms m f).next (countM m true atoms)

def countPairsCost := pairedCost atoms m f + countCost m true atoms (pairedF atoms m f) + 1

@[simp] theorem countPairsM_out : (countPairsM atoms m f).out = countPairs atoms m f := by
  simp only [countPairsM,Meter.next,pairedFM_out,countM_out,countPairs]

theorem countPairsM_steps : (countPairsM atoms m f).steps = countPairsCost atoms m f := by
  simp only [countPairsM,Meter.next,pairedFM_out,pairedFM_steps,countM_steps,countPairsCost]

def countOutcomeM := (prepareM atoms m f s).next fun p => countM m false atoms p.2

def countOutcomeCost := prepareCost atoms m f s + countCost m false atoms (query atoms m f s) + 1

@[simp] theorem countOutcomeM_out :
    (countOutcomeM atoms m f s).out = countOutcome atoms m f s := by
  simp only [countOutcomeM,Meter.next,prepareM_out,countM_out,countOutcome]

theorem countOutcomeM_steps :
    (countOutcomeM atoms m f s).steps = countOutcomeCost atoms m f s := by
  simp only [countOutcomeM,Meter.next,prepareM_out,prepareM_steps,countM_steps,countOutcomeCost]

variable [Fintype I] (full : ∀ i, i ∈ atoms)
include full

theorem countPairsM_spec :
    (#(pairs m (domain f)) = match (countPairsM atoms m f).out with
      | some n => (n : Cardinal)
      | none => 𝔠) ∧
    (countPairsM atoms m f).steps = countPairsCost atoms m f :=
  ⟨by rw [countPairsM_out]; exact countPairs_spec m f full,countPairsM_steps ..⟩

theorem countOutcomeM_spec :
    (#(orbit m false '' {x | x ∈ domain f ∧ Is m (domain f) x s}) =
      match (countOutcomeM atoms m f s).out with
      | some n => (n : Cardinal)
      | none => 𝔠) ∧
    (countOutcomeM atoms m f s).steps = countOutcomeCost atoms m f s :=
  ⟨by rw [countOutcomeM_out]; exact countOutcome_spec m f full s,countOutcomeM_steps ..⟩

assert_kernel_only pairedFM_out
assert_kernel_only pairedFM_steps
assert_kernel_only countPairsM_out
assert_kernel_only countPairsM_steps
assert_kernel_only countOutcomeM_out
assert_kernel_only countOutcomeM_steps
assert_kernel_only countPairsM_spec
assert_kernel_only countOutcomeM_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit
