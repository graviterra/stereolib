import TetraStereo.Combinatorics.UniversalRecoverNormalize

/-!
# Two 245-site blocks with equal weight and equal second moment modulo 5

In row i modulo 5 the first block uses the earliest 28,3,3,3,4 sites.
The second uses all multiples of 7 in rows 0,3,4 together with the
first twenty positive multiples of 5 outside column 0 modulo 7.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Collision
open Finset

def x (j : ℕ) : Bool :=
  let i := j % 245
  decide (i / 5 < if i % 5 = 0 then 28 else if i % 5 = 4 then 4 else 3)

def y (j : ℕ) : Bool :=
  let i := j % 245
  decide ((i % 7 = 0 ∧ (i % 5 = 0 ∨ 3 ≤ i % 5)) ∨ (i % 5 = 0 ∧ i ≤ 115))

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem weight_x : weight 245 x = 41 := by decide
theorem weight_y : weight 245 y = 41 := by decide

theorem errors_x : mismatch 245 (pulse 5) x = 34 := by decide
theorem errors_y : mismatch 245 (pulse 7) y = 34 := by decide

theorem word_x : Word 245 x :=
  ⟨fun j => by simp [x], by rw [weight_x]; decide, by rw [weight_x]; decide⟩

theorem word_y : Word 245 y :=
  ⟨fun j => by simp [y], by rw [weight_y]; decide, by rw [weight_y]; decide⟩

def rowSize (w : ℕ → Bool) (i : ℕ) : ℕ :=
  ((range 245).filter fun j => w j = true ∧ j % 5 = i).card

theorem rows_x :
    rowSize x 0 = 28 ∧ rowSize x 1 = 3 ∧ rowSize x 2 = 3 ∧
    rowSize x 3 = 3 ∧ rowSize x 4 = 4 := by decide

theorem rows_y :
    rowSize y 0 = 27 ∧ rowSize y 1 = 0 ∧ rowSize y 2 = 0 ∧
    rowSize y 3 = 7 ∧ rowSize y 4 = 7 := by decide

assert_kernel_only weight_x
assert_kernel_only weight_y
assert_kernel_only errors_x
assert_kernel_only errors_y
assert_kernel_only word_x
assert_kernel_only word_y
assert_kernel_only rows_x
assert_kernel_only rows_y
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Collision
