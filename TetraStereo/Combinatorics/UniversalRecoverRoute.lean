import TetraStereo.Combinatorics.UniversalRecoverTwelve
import TetraStereo.Combinatorics.UniversalRecoverCollisionFull
import TetraStereo.Combinatorics.UniversalRecoverPalette

/-! # From unlike launches to periodicity witnesses, and an obstruction for every time -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

/-- Each residue contributes the unordered pairs with opposite colors.
Use the integral balance to avoid truncation when subtracting counts. -/
def witnesses (w : ZMod n → Bool) (p : ℕ) :=
  ∑ i : Fin p, counts w p i * (n / p - counts w p i)

theorem spread_witnesses (w : ZMod n → Bool) {p : ℕ} (pn : p ∣ n) :
    spread w p = 2 * p * witnesses w p := by
  have size (i : Fin p) : counts w p i ≤ n / p := by
    have hp := Nat.pos_of_dvd_of_pos pn (NeZero.pos n)
    refine le_trans (b := (univ.filter (fun j : ZMod n => j.val % p = i.val)).card)
      (card_le_card (fun j h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩)) ?_
    rw [← card_range (n / p)]
    apply card_le_card_of_injOn (fun j => j.val / p)
    · intro j _
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel pn]
      exact j.val_lt
    · intro a ha b hb e
      apply ZMod.val_injective n
      have eq := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      change a.val / p = b.val / p at e
      exact (Nat.mod_add_div _ p).symm.trans (by rw [eq,e,Nat.mod_add_div])
  have eq : witnesses w p + mom w p = n / p * upCount w := by
    rw [← sum_counts w pn, witnesses,mom,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_two,← Nat.left_distrib,Nat.sub_add_cancel (size i),mul_comm]
  exact Nat.add_right_cancel ((spread_mom w pn).trans (by rw [← eq,Nat.mul_add]))

/-- Integer form of the conditional variance decomposition. The sum on the
left divided by p n² is the variance of the p folded means. -/
theorem within_between (w : ZMod n → Bool) {p : ℕ} (pn : p ∣ n) :
    (∑ i : Fin p, ((p : ℤ) * counts w p i - upCount w)^2) +
        (p : ℤ)^2 * witnesses w p =
      (p : ℤ) * upCount w * (n - (upCount w : ℤ)) := by
  have eq : p * witnesses w p + p * mom w p = n * upCount w := by
    have r := spread_mom w pn
    rw [spread_witnesses w pn, Nat.mul_assoc, Nat.mul_assoc,← Nat.mul_add,Nat.mul_assoc,
        ← Nat.mul_assoc p, Nat.mul_div_cancel' pn] at r
    omega
  have e : (p : ℤ) * witnesses w p + (p : ℤ) * mom w p = (n : ℤ) * upCount w :=
    by exact_mod_cast eq
  have sc : (∑ i : Fin p, (counts w p i : ℤ)) = upCount w := by
    exact_mod_cast sum_counts w pn
  have sm : (∑ i : Fin p, (counts w p i : ℤ)^2) = mom w p := by
    simp [mom]
  have expansion (a : ℤ) : ((p : ℤ)*a-upCount w)^2 =
      (p : ℤ)^2*a^2 - (2*p*upCount w : ℤ)*a + (upCount w : ℤ)^2 := by ring
  simp only [expansion,sum_add_distrib,sum_sub_distrib,← mul_sum,sm,sc,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_assoc (p : ℤ) (upCount w : ℤ),mul_sub,mul_comm (upCount w : ℤ) (n : ℤ),← e]
  ring

namespace Collision.Full

theorem entire_record :
    Defect.register 1470 x ≠ Defect.register 1470 y ∧
    mismatch 1470 (pulse 5) x = 204 ∧ mismatch 1470 (pulse 7) y = 204 ∧
    traffic (Defect.register 1470 x) = traffic (Defect.register 1470 y) :=
  ⟨distinct,distances_1470.1,distances_1470.2,same twelve⟩

theorem no_decoder :
    ¬ ∃ F : (ℕ → ℕ) → ℕ, ∀ p a (w : ZMod 1470 → Bool),
      PrimeWord 1470 p a → Close a w 204 → F (traffic w) = p :=
  impossible_204 twelve

end Collision.Full

assert_kernel_only spread_witnesses
assert_kernel_only within_between
assert_kernel_only Collision.Full.entire_record
assert_kernel_only Collision.Full.no_decoder
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
