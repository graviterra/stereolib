import TetraStereo.Combinatorics.FourLawCutoff

namespace TetraStereo.Four
open Finset
section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

set_option maxRecDepth 16384
set_option maxHeartbeats 5200000

theorem three : orderAt 3 = 2 := by
  have up : orderAt 3 ≤ 2 := cutoff.mpr (minority_bound (by decide) (by decide) (by decide))
  let x : ZMod 3 → Bool := fun _ => false
  let y : ZMod 3 → Bool := fun i => decide (i = 0)
  have a : Tie 1 x y := by decide +kernel
  have b : ¬ Tie 2 x y := by decide +kernel
  have z := lower (moment_law.mp a) (fun h => b (moment_law.mpr (view_eq h _)))
  omega

def line7 (i : ZMod 7) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 2)
def bent7 (i : ZMod 7) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 3)

theorem seven : orderAt 7 = 4 := by
  have up : orderAt 7 ≤ 4 := cutoff.mpr (minority_bound (by decide) (by decide) (by decide))
  have a : Tie 2 line7 bent7 := by decide +kernel
  have b : ¬ Tie 4 line7 bent7 := by decide +kernel
  have z := lower ((parity (by decide)).mpr (moment_law.mp a))
    (fun h => b (moment_law.mpr (view_eq h _)))
  omega

theorem eleven : orderAt 11 = 6 := by
  have up : orderAt 11 ≤ 6 := cutoff.mpr (minority_bound (by decide) (by decide) (by decide))
  have z := lower (complete_record.mp Eleven.equal_five) Eleven.distinct
  omega

theorem omega_fails : ¬ ∃ f : ℕ → ℕ, ∀ n : ℕ, [NeZero n] →
    orderAt n = f n.primeFactors.card := by
  rintro ⟨f,h⟩
  have a := h 3
  have b := h 7
  rw [three, show Nat.primeFactors 3 = {3} by decide +kernel] at a
  rw [seven, show Nat.primeFactors 7 = {7} by decide +kernel] at b
  simp only [card_singleton] at a b
  omega

assert_kernel_only three
assert_kernel_only seven
assert_kernel_only eleven
assert_kernel_only omega_fails

end Law

end
end TetraStereo.Four
