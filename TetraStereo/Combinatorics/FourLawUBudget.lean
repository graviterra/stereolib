import TetraStereo.Combinatorics.FourLawUFinish

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

variable {test : Oracle n} {L : List (ZMod n)}

theorem small (x : Word n) : (blocks x).card ≤ n * n := by
  have le : Fintype.card (Dir n) ≤ n := by
    simpa [ZMod.card] using Fintype.card_le_of_injective
      (fun d : Dir n => d.val) Units.val_injective
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,ZMod.card]
  exact Nat.mul_le_mul_right n le

/-- Counts all decisions including the test of the empty assignment.
Duplicate child states coalesce before filtering. -/
def calls (test : Oracle n) : List (ZMod n) → ℕ
  | [] => 1
  | i::L => calls test L +
    (((front test L) ×ˢ (univ : Finset Bool)).image (extend i)).card

theorem budget (h : Correct x test) (L : List (ZMod n)) :
    calls test L ≤ 1 + L.length * (n*n*(n+1)*2) := by
  induction L with
  | nil => simp [calls]
  | cons i L ih =>
    rw [calls,List.length_cons,add_mul,one_mul,← add_assoc]
    apply Nat.add_le_add ih
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ ((width h L).trans (Nat.mul_le_mul_right _ (small x)))

theorem decoder (h : Correct x test) (full : L.toFinset = univ)
    (once : L.Nodup) (o : ∀ i, Order raw 2 (F i)) (a : Ortho x F)
    (low : uncertainty x F < (r:ℝ)) :
    calls test L ≤ 1 + n * (n*n*(n+1)*2) ∧
    (answer test (ones x).card L).Nonempty ∧ answer test (ones x).card L ⊆ blocks x := by
  have e := List.toFinset_card_of_nodup once
  rw [full,card_univ,ZMod.card] at e
  exact ⟨by simpa only [← e] using budget h L,(succeeds h full).mpr (win o a low),sound h full⟩

assert_kernel_only budget
assert_kernel_only decoder
#print axioms decoder

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
