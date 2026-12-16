import TetraStereo.Combinatorics.UniversalRecoverNormalize

/-!
# Two binary 490-site blocks for the complete-record collision

The coordinates of the construction are the residues modulo 5 and 2
and the low and high base-seven digits modulo 49. Each binary word is
extended periodically. Its 68 substitutions are counted against the
indicated pulse in one 490-site block.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Collision.Full
open Finset

def x (j : ℕ) : Bool :=
  let i := j % 490
  let a := i % 5
  let b := i % 7
  let c := i / 7 % 7
  let d := i % 2
  if a = 0 then
    decide (c < if b = 1 then 2 else if b = 4 then 5 else if b < 4 then 7 else 0)
  else if b = 0 then
    if a ≤ 2 then decide (c < 3)
    else if a = 3 then decide (c = 0 ∨ c = 3 ∨ c = 4)
    else decide (c = 1 ∨ c = 3 ∨ c = 5 ∨ (c = 4 ∧ d = 1))
  else decide (b = 1 ∧ a = 4 ∧ d = 0 ∧ c = 2)

def y (j : ℕ) : Bool :=
  let i := j % 490
  let a := i % 5
  let b := i % 7
  let c := i / 7 % 7
  let d := i % 2
  if b = 0 then decide (a = 0 ∨ 3 ≤ a)
  else decide (a = 0 ∧ c < if b = 5 then 3+d else if b = 6 then 5-d else 3)

def EqualMoments : Prop :=
  ∀ g : ℕ, g ∣ 490 → mom (Defect.register 490 x) g = mom (Defect.register 490 y) g

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem weight_x : weight 490 x = 82 := by decide
theorem weight_y : weight 490 y = 82 := by decide
theorem errors_x : mismatch 490 (pulse 5) x = 68 := by decide
theorem errors_y : mismatch 490 (pulse 7) y = 68 := by decide

theorem word_x : Word 490 x :=
  ⟨fun j => by simp [x], by rw [weight_x]; decide, by rw [weight_x]; decide⟩

theorem word_y : Word 490 y :=
  ⟨fun j => by simp [y], by rw [weight_y]; decide, by rw [weight_y]; decide⟩

assert_kernel_only weight_x
assert_kernel_only weight_y
assert_kernel_only errors_x
assert_kernel_only errors_y
assert_kernel_only word_x
assert_kernel_only word_y
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Collision.Full
