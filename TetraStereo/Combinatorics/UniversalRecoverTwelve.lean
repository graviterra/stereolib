import TetraStereo.Combinatorics.UniversalRecoverCollisionFullBlocks
import TetraStereo.Combinatorics.UniversalRecoverSupportPairs

/-! # All twelve moments of the two 490-site blocks agree -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic.Collision.Full
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def tally (w : ℕ → Bool) (g : ℕ) :=
  let s := (range 490).filter fun j => w j = true
  ∑ i ∈ s, (s.filter fun j => j % g = i % g).card

private theorem at1 : tally x 1 = 6724 ∧ tally y 1 = 6724 := by decide

private theorem at2 : tally x 2 = 3362 ∧ tally y 2 = 3362 := by decide

private theorem at5 : tally x 5 = 3308 ∧ tally y 5 = 3308 := by decide

private theorem at7 : tally x 7 = 2038 ∧ tally y 7 = 2038 := by decide

private theorem at10 : tally x 10 = 1654 ∧ tally y 10 = 1654 := by decide

private theorem at14 : tally x 14 = 1020 ∧ tally y 14 = 1020 := by decide

private theorem at35 : tally x 35 = 862 ∧ tally y 35 = 862 := by decide

private theorem at49 : tally x 49 = 330 ∧ tally y 49 = 330 := by decide

private theorem at70 : tally x 70 = 432 ∧ tally y 70 = 432 := by decide

private theorem at98 : tally x 98 = 166 ∧ tally y 98 = 166 := by decide

private theorem at245 : tally x 245 = 162 ∧ tally y 245 = 162 := by decide

private theorem at490 : tally x 490 = 82 ∧ tally y 490 = 82 := by decide

private theorem divisors (g : ℕ) (hg : g ∣ 490) :
    g = 1 ∨
    g = 2 ∨
    g = 5 ∨
    g = 7 ∨
    g = 10 ∨
    g = 14 ∨
    g = 35 ∨
    g = 49 ∨
    g = 70 ∨
    g = 98 ∨
    g = 245 ∨
    g = 490 := by
  have all : ∀ i : Fin 491, i.val ∣ 490 →
    i.val = 1 ∨
    i.val = 2 ∨
    i.val = 5 ∨
    i.val = 7 ∨
    i.val = 10 ∨
    i.val = 14 ∨
    i.val = 35 ∨
    i.val = 49 ∨
    i.val = 70 ∨
    i.val = 98 ∨
    i.val = 245 ∨
    i.val = 490 := by decide
  exact all ⟨g,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg)⟩ hg

/-- The moments agree also at every mixed order and every prime power. -/
theorem twelve : EqualMoments := by
  intro g hg
  rw [pairs _ hg, pairs _ hg]
  change tally x g = tally y g
  rcases divisors g hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at1.1.trans at1.2.symm
  · exact at2.1.trans at2.2.symm
  · exact at5.1.trans at5.2.symm
  · exact at7.1.trans at7.2.symm
  · exact at10.1.trans at10.2.symm
  · exact at14.1.trans at14.2.symm
  · exact at35.1.trans at35.2.symm
  · exact at49.1.trans at49.2.symm
  · exact at70.1.trans at70.2.symm
  · exact at98.1.trans at98.2.symm
  · exact at245.1.trans at245.2.symm
  · exact at490.1.trans at490.2.symm

assert_kernel_only twelve

end Intrinsic.Collision.Full
end TetraStereo.Combinatorics.Universal.Recover
