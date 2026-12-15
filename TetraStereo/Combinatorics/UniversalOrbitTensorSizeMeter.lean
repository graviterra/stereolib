import TetraStereo.Combinatorics.UniversalOrbitTensorSize
import TetraStereo.Combinatorics.UniversalChoiceCostCensus

/-!
# Arithmetic RAM cost of counting a real formula domain

One census supplies both the residual test and the candidate finite
cardinality. Count the record list even when the residual test succeeds.
The residual formula includes every decoded pin. One extra real
satisfiability decision suffices after the component census.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut

open HexagonCage.Runtime Work Cell Cardinal

variable {α : Type}

def residualM (f : Formula α) (rs : List (Record α)) :=
  (((Work.foldM .bot Formula.or bindingsM rs).localOp Formula.not).localOp f.and)

def residualCost (rs : List (Record α)) := cells rs bindingsCost + 1 + 1

@[simp] theorem residualM_out (f : Formula α) (rs : List (Record α)) :
    (residualM f rs).out = residual f rs := by
  simp only [residualM,Meter.localOp,foldM_out,bindingsM_out,residual,Formula.any]

theorem residualM_steps (f : Formula α) (rs : List (Record α)) :
    (residualM f rs).steps = residualCost rs := by
  simp only [residualM,Meter.localOp,foldM_steps,bindingsM_steps,residualCost]

variable [DecidableEq α] (xs : List α) (f : Formula α)

def sizeM :=
  (censusM xs f).next fun rs =>
    ((residualM f rs).next (decideSatM xs)).both (Cover.countM rs)
      fun hit n => if hit then none else some n

def sizeCost :=
  let rs := census xs f
  censusCost xs f +
    (residualCost rs + work xs (residual f rs) + 1 + (rs.length + 1) + 1) + 1

@[simp] theorem sizeM_out : (sizeM xs f).out = size xs f := by
  simp only [sizeM,Meter.next,Meter.both,censusM_out,residualM_out,decideSatM_out,
    Cover.countM_out,size]

theorem sizeM_steps : (sizeM xs f).steps = sizeCost xs f := by
  simp only [sizeM,Meter.next,Meter.both,censusM_out,censusM_steps,residualM_out,residualM_steps,
    decideSatM_steps,Cover.countM_steps,sizeCost]

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem sizeM_spec :
    (#(domain f) = match (sizeM xs f).out with
      | some n => (n : Cardinal)
      | none => 𝔠) ∧
    (sizeM xs f).steps = sizeCost xs f :=
  ⟨by rw [sizeM_out]; exact size_spec full f,sizeM_steps ..⟩

theorem sizeM_records {n : ℕ} (h : (sizeM xs f).out = some n) :
    (census xs f).length = n ∧ (census xs f).Nodup ∧
    (∀ r ∈ census xs f, verify xs f r = true) ∧
    (∀ y, f.Holds y ↔ ∃! r, r ∈ census xs f ∧ States r y) ∧
    (∀ y, f.Holds y → ∀ i, IsAlgebraic ℚ (y i)) := by
  rw [sizeM_out] at h
  exact ⟨((finite_iff full).mp h).1,census_nodup full f,fun _ hr => census_sound full hr,
    finite_partition full h,finite_algebraic full h⟩

assert_kernel_only residualM_out
assert_kernel_only residualM_steps
assert_kernel_only sizeM_out
assert_kernel_only sizeM_steps
assert_kernel_only sizeM_spec
assert_kernel_only sizeM_records

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
