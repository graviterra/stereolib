import TetraStereo.Combinatorics.UniversalEnergyExact
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Cost of a terminating search without a supplied fuel count

The witness of termination lives in Prop. Each step calls the actual
test once and charges one control step. The first successful trial is
included. The cost identity uses the least successful index.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open HexagonCage.Runtime

variable (t : ℕ → Meter Bool) (f : ℕ → Bool) (spec : ∀ i, (t i).out = f i)
  (h : ∃ i, f i = true)

private theorem advance (i : ℕ) (hi : i ≤ Nat.find h) (no : (t i).out ≠ true)
    (ok : ∀ j, (t j).out = f j) : i+1 ≤ Nat.find h := by
  exact Nat.lt_of_le_of_ne hi fun e => no (by rw [ok,e]; exact Nat.find_spec h)

def searchFrom (i : ℕ) (hi : i ≤ Nat.find h) (ok : ∀ j, (t j).out = f j) : Meter ℕ :=
  let trial := t i
  if yes : trial.out = true then ⟨i,trial.steps+1⟩
  else
    let tail := searchFrom (i+1) (advance t f h i hi yes ok) ok
    ⟨tail.out,trial.steps + 1 + tail.steps⟩
termination_by Nat.find h - i
decreasing_by
  have := advance t f h i hi yes ok
  omega

def search (ok : ∀ j, (t j).out = f j) := searchFrom t f h 0 (Nat.zero_le _) ok

def scanCost (w : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.Ico 0 (n+1), (w i + 1)

include spec

theorem searchFrom_eq (i : ℕ) (hi : i ≤ Nat.find h) :
    searchFrom t f h i hi spec =
      ⟨Nat.find h,∑ j ∈ Finset.Ico i (Nat.find h + 1), ((t j).steps + 1)⟩ := by
  rw [searchFrom]
  dsimp only
  split
  next yes =>
    have eq := le_antisymm hi (Nat.find_min' h (by rwa [← spec]))
    subst i
    simp
  next no =>
    rw [searchFrom_eq (i+1) (advance t f h i hi no spec),
      Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hi)]
termination_by Nat.find h - i
decreasing_by
  have := advance t f h i hi (by assumption) spec
  omega

theorem search_out : (search t f h spec).out = Nat.find h := by
  rw [search,searchFrom_eq]

theorem search_steps (w : ℕ → ℕ) (hw : ∀ j, (t j).steps = w j) :
    (search t f h spec).steps = scanCost w (Nat.find h) := by
  rw [search,searchFrom_eq]
  simp only [scanCost,hw]

assert_kernel_only search_out
assert_kernel_only search_steps
end TetraStereo.Combinatorics.Universal.Energy
