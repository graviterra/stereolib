import TetraStereo.Combinatorics.UniversalChoiceCostPieces

/-! # Arithmetic work for one exact record per path component

Pruning traverses the surviving suffix once per candidate. An eager
scan charges both path formulas and a joint satisfiability test for
every comparison, including comparisons after the first match.
-/

namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonCage.Runtime Work Cell Energy.Scale
variable {α : Type}
variable [DecidableEq α] (xs : List α) (f : Formula α)

def overlapsM (r s : Record α) :=
  ((blockM xs f r).both (blockM xs f s) Formula.and).next (decideSatM xs)

def overlapsCost (r s : Record α) :=
  blockCost xs f r + blockCost xs f s + 1 + work xs ((block xs f r).and (block xs f s)) + 1

@[simp] theorem overlapsM_out (r s : Record α) : (overlapsM xs f r s).out = overlaps xs f r s := by
  simp only [overlapsM,Meter.next,Meter.both,blockM_out,decideSatM_out,overlaps]

theorem overlapsM_steps (r s : Record α) :
    (overlapsM xs f r s).steps = overlapsCost xs f r s := by
  simp only [overlapsM,Meter.next,Meter.both,blockM_out,blockM_steps,decideSatM_steps,overlapsCost]

def pruneM : List (Record α) → Meter (List (Record α))
  | [] => unitOp []
  | r :: rs =>
    (pruneM rs).next fun tail =>
      (forAny tail (overlapsM xs f r)).localOp fun hit => if hit then tail else r :: tail

def pruneCost : List (Record α) → ℕ
  | [] => 1
  | r :: rs => pruneCost rs + (cells (prune xs f rs) (overlapsCost xs f r) + 1) + 1

@[simp] theorem pruneM_out (rs : List (Record α)) : (pruneM xs f rs).out = prune xs f rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [pruneM,Meter.next,Meter.localOp,forAny,ih,overlapsM_out,prune]

theorem pruneM_steps (rs : List (Record α)) : (pruneM xs f rs).steps = pruneCost xs f rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [pruneM,Meter.next,Meter.localOp,forAny,ih,pruneM_out,overlapsM_steps,pruneCost]

def censusM := (samplesM xs f).next (pruneM xs f)
def censusCost := samplesCost xs f + pruneCost xs f (samples xs f) + 1

@[simp] theorem censusM_out : (censusM xs f).out = census xs f := by
  simp only [censusM,Meter.next,samplesM_out,pruneM_out,census]

theorem censusM_steps : (censusM xs f).steps = censusCost xs f := by
  simp only [censusM,Meter.next,samplesM_steps,samplesM_out,pruneM_steps,censusCost]

theorem censusM_spec [Fintype α] (full : ∀ i, i ∈ xs) :
    (censusM xs f).out.length = Nat.card (ZerothHomotopy (domain f)) ∧
    (censusM xs f).out.Nodup ∧
    (∀ r ∈ (censusM xs f).out, verify xs f r = true) ∧
    (∀ x, f.Holds x ↔ ∃! r, r ∈ (censusM xs f).out ∧ (block xs f r).Holds x) ∧
    (censusM xs f).steps = censusCost xs f := by
  rw [censusM_out]
  exact ⟨census_count full f,census_nodup full f,fun _ hr => census_sound full hr,
    census_partition full f,censusM_steps _ _⟩

assert_kernel_only overlapsM_out
assert_kernel_only overlapsM_steps
assert_kernel_only pruneM_out
assert_kernel_only pruneM_steps
assert_kernel_only censusM_out
assert_kernel_only censusM_steps
assert_kernel_only censusM_spec

end TetraStereo.Combinatorics.Universal.Choice
