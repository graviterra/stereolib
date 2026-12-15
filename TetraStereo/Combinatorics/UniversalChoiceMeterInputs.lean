import TetraStereo.Combinatorics.UniversalChoiceMeter
import TetraStereo.Combinatorics.UniversalMeterGraph
import TetraStereo.Combinatorics.UniversalMeterStereo

/-!
# Arithmetic RAM bounds including graph and mixed-stereo input compilation

Each call constructs the entire coordinate list and the shared constraint
formula before invoking either algebraic witness construction or the
independent record verifier. The graph path allocates all fifteen names
per atom even when the shell is optional. Mixed constraints use three.
-/

namespace TetraStereo.Combinatorics.Universal.Choice

open HexagonCage.Runtime Work HexagonCage

variable {I : Type} [DecidableEq I]

section Graph
variable (G : I → I → Prop) [DecidableRel G]
  (atoms : List I) (hands : List (Hand I)) (capped : Bool)

def graphProduceM :=
  ((graphVarsM atoms).both (graphFormulaM G atoms hands capped) Prod.mk).next fun z =>
    produceM z.1 z.2

def graphProduceCost :=
  graphVarsCost atoms.length + graphFormulaCost atoms.length hands.length capped + 1 +
    produceCost (graphVars atoms) (graphFormula G atoms hands capped) + 1

@[simp] theorem graphProduceM_out :
    (graphProduceM G atoms hands capped).out =
      produce pickCode (graphVars atoms) (graphFormula G atoms hands capped) := by
  simp only [graphProduceM,Meter.both,Meter.next,graphVarsM_out,graphFormulaM_out,produceM_out]

theorem graphProduceM_bound :
    (graphProduceM G atoms hands capped).steps ≤ graphProduceCost G atoms hands capped := by
  simp only [graphProduceM,Meter.both,Meter.next,graphVarsM_out,graphFormulaM_out,
    graphVarsM_steps,produceM_steps,graphProduceCost]
  gcongr
  exact graphFormulaM_bound G atoms hands capped

variable (r : Record (Coord I))

def graphVerifyM :=
  ((graphVarsM atoms).both (graphFormulaM G atoms hands capped) Prod.mk).next fun z =>
    verifyM z.1 z.2 r

def graphVerifyCost :=
  graphVarsCost atoms.length + graphFormulaCost atoms.length hands.length capped + 1 +
    verifyCost (graphVars atoms) (graphFormula G atoms hands capped) r + 1

@[simp] theorem graphVerifyM_out :
    (graphVerifyM G atoms hands capped r).out =
      verify (graphVars atoms) (graphFormula G atoms hands capped) r := by
  simp only [graphVerifyM,Meter.both,Meter.next,graphVarsM_out,graphFormulaM_out,verifyM_out]

theorem graphVerifyM_bound :
    (graphVerifyM G atoms hands capped r).steps ≤ graphVerifyCost G atoms hands capped r := by
  simp only [graphVerifyM,Meter.both,Meter.next,graphVarsM_out,graphFormulaM_out,
    graphVarsM_steps,verifyM_steps,graphVerifyCost]
  gcongr
  exact graphFormulaM_bound G atoms hands capped

end Graph

section Stereo
variable (atoms : List I) (cs : List (UniversalStereo.Constraint I))

def stereoProduceM :=
  ((stereoVarsM atoms).both (stereoCompileM atoms cs) Prod.mk).next fun z =>
    produceM z.1 z.2

def stereoProduceCost :=
  1 + atoms.length * 11 + stereoCompileCost atoms.length cs.length + 1 +
    produceCost (UniversalStereo.coordinates atoms) (UniversalStereo.compile atoms cs) + 1

@[simp] theorem stereoProduceM_out :
    (stereoProduceM atoms cs).out =
      produce pickCode (UniversalStereo.coordinates atoms) (UniversalStereo.compile atoms cs) := by
  simp only [stereoProduceM,Meter.both,Meter.next,stereoVarsM_out,stereoCompileM_out,produceM_out]

theorem stereoProduceM_bound :
    (stereoProduceM atoms cs).steps ≤ stereoProduceCost atoms cs := by
  simp only [stereoProduceM,Meter.both,Meter.next,stereoVarsM_out,stereoCompileM_out,
    stereoVarsM_steps,produceM_steps,stereoProduceCost]
  gcongr
  exact stereoCompileM_bound atoms cs

variable (r : Record (UniversalStereo.Coord I))

def stereoVerifyM :=
  ((stereoVarsM atoms).both (stereoCompileM atoms cs) Prod.mk).next fun z =>
    verifyM z.1 z.2 r

def stereoVerifyCost :=
  1 + atoms.length * 11 + stereoCompileCost atoms.length cs.length + 1 +
    verifyCost (UniversalStereo.coordinates atoms) (UniversalStereo.compile atoms cs) r + 1

@[simp] theorem stereoVerifyM_out :
    (stereoVerifyM atoms cs r).out =
      verify (UniversalStereo.coordinates atoms) (UniversalStereo.compile atoms cs) r := by
  simp only [stereoVerifyM,Meter.both,Meter.next,stereoVarsM_out,stereoCompileM_out,verifyM_out]

theorem stereoVerifyM_bound :
    (stereoVerifyM atoms cs r).steps ≤ stereoVerifyCost atoms cs r := by
  simp only [stereoVerifyM,Meter.both,Meter.next,stereoVarsM_out,stereoCompileM_out,
    stereoVarsM_steps,verifyM_steps,stereoVerifyCost]
  gcongr
  exact stereoCompileM_bound atoms cs

end Stereo

assert_kernel_only graphProduceM_out
assert_kernel_only graphProduceM_bound
assert_kernel_only graphVerifyM_out
assert_kernel_only graphVerifyM_bound
assert_kernel_only stereoProduceM_out
assert_kernel_only stereoProduceM_bound
assert_kernel_only stereoVerifyM_out
assert_kernel_only stereoVerifyM_bound

end TetraStereo.Combinatorics.Universal.Choice
