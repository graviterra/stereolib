import TetraStereo.Combinatorics.UniversalCellAlgebraicMeterRank
import TetraStereo.Combinatorics.UniversalCellThresholdMeter

/-!
# Arithmetic RAM cost of algebraic threshold encoding

Build the boundary formula once and the cut coefficients once. Use the
boundary formula to resolve symbolic branch guards at the selected root.
The projection, signed query construction, and all selected guard tests
are included. The cost is for encoding after the input formula is given.
It does not include validation of the input family's order properties.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open HexagonCage.Runtime Set

def rootCodeM (f : Formula Unit) : Meter RootCode :=
  ((boundaryM f).both (cutCoeffsM f) Prod.mk).next fun z => encodeRootM z.1 z.2

def rootCodeCost (f : Formula Unit) :=
  boundaryCost f + cutCoeffsCost f + 1 + encodeRootCost (boundary f) (cutCoeffs f) + 1

@[simp] theorem rootCodeM_out (f : Formula Unit) : (rootCodeM f).out = rootCode f := by
  simp only [rootCodeM,Meter.next,Meter.both,boundaryM_out,cutCoeffsM_out,encodeRootM_out,rootCode]

theorem rootCodeM_steps (f : Formula Unit) : (rootCodeM f).steps = rootCodeCost f := by
  simp only [rootCodeM,Meter.next,Meter.both,boundaryM_out,cutCoeffsM_out,boundaryM_steps,
    cutCoeffsM_steps,encodeRootM_steps,rootCodeCost]

theorem rootCodeM_spec (f : Formula Unit) (up : Upward f) (hne : (ray f).Nonempty)
    (hb : BddBelow (ray f)) :
    Represents (rootCodeM f).out (sInf (ray f)) ∧
      ray (decodeRoot (rootCodeM f).out) = {sInf (ray f)} ∧
      (rootCodeM f).steps = rootCodeCost f :=
  ⟨by rw [rootCodeM_out]; exact rootCode_spec f up hne hb,
    by rw [rootCodeM_out]; exact rootCode_roundtrip f up hne hb,rootCodeM_steps f⟩

/-- Singleton presentations already name the exact point and do not
need a boundary computation. -/
def singletonCodeM (f : Formula Unit) : Meter RootCode := (cutCoeffsM f).next (encodeRootM f)

def singletonCodeCost (f : Formula Unit) :=
  cutCoeffsCost f + encodeRootCost f (cutCoeffs f) + 1

@[simp] theorem singletonCodeM_out (f : Formula Unit) :
    (singletonCodeM f).out = singletonCode f := by
  simp only [singletonCodeM,Meter.next,cutCoeffsM_out,encodeRootM_out,singletonCode]

theorem singletonCodeM_steps (f : Formula Unit) :
    (singletonCodeM f).steps = singletonCodeCost f := by
  simp only [singletonCodeM,Meter.next,cutCoeffsM_out,cutCoeffsM_steps,encodeRootM_steps,
    singletonCodeCost]

assert_kernel_only rootCodeM_out
assert_kernel_only rootCodeM_steps
assert_kernel_only rootCodeM_spec
assert_kernel_only singletonCodeM_out
assert_kernel_only singletonCodeM_steps

end TetraStereo.Combinatorics.Universal.Cell
