import TetraStereo.Combinatorics.FourUniversal
import Mathlib.Data.Nat.Totient

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Combinatorics.Universal.Recover.Critical

theorem generator_count (n : ℕ) [NeZero n] : (generators n).card = n.totient := by
  rw [← ZMod.card_units_eq_totient]
  simpa only [generators,Fintype.card_subtype] using
    (Fintype.card_congr (ZMod.unitsEquivCoprime (n := n))).symm

theorem whole_word (h : Even k) (pos : 0 < k) (size : n.totient * n < 2^k) :
    parityCounts k w = parityCounts k v ↔
    ∃ (a : ZMod n) (d : (ZMod n)ˣ), w = step a d v ∨ w = flip (step a d v) := by
  rw [one_arity h pos]
  exact reconstruct h (by rwa [generator_count])

theorem whole_210 (x y : ZMod 210 → Bool) :
    parityCounts 14 x = parityCounts 14 y ↔ x ∈ views y := by
  rw [has_view]
  refine whole_word (by decide) (by decide) ?_
  rw [show 210 = 2*(3*(5*7)) by decide,Nat.totient_mul (by decide),
    Nat.totient_mul (by decide : Nat.Coprime 3 (5*7)),
    Nat.totient_mul (by decide : Nat.Coprime 5 7),
    Nat.totient_prime (by decide : Nat.Prime 2),Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 5),Nat.totient_prime (by decide : Nat.Prime 7)]
  decide

theorem whole_1470 (x y : ZMod 1470 → Bool) :
    parityCounts 20 x = parityCounts 20 y ↔ x ∈ views y := by
  rw [has_view]
  refine whole_word (by decide) (by decide) ?_
  rw [show 1470 = 2*(3*(5*7^2)) by decide,Nat.totient_mul (by decide),
    Nat.totient_mul (by decide : Nat.Coprime 3 (5*7^2)),
    Nat.totient_mul (by decide : Nat.Coprime 5 (7^2)),
    Nat.totient_prime (by decide : Nat.Prime 2),Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 5),Nat.totient_prime_pow
      (by decide : Nat.Prime 7) (by decide : 0 < 2)]
  decide

theorem sparse_four (size : (ones w).card ≤ 4 ∨ (ones (flip w)).card ≤ 4) :
    parityCounts 4 w = parityCounts 4 v ↔ w ∈ views v :=
  minority (by decide) (by decide) size

theorem phase_transition (m : ℕ) [NeZero m] (e : ℕ) (lo : 204*m ≤ e) (hi : e < 210*m) :
    (¬ Reads label e (record (n := 210*(7*m)) 3)) ∧
    Reads label e (parityCounts (n := 210*(7*m)) 4) := by
  refine ⟨?_,(parity_sharp fourSystem _).mpr ((safe_iff e).mpr (by omega))⟩
  rintro ⟨d,h⟩
  apply (necessary_four m).1
  exact ⟨d,fun p x u hp hx hu => h p x u hp hx (le_trans hu lo)⟩

assert_kernel_only whole_word
assert_kernel_only sparse_four
assert_kernel_only whole_210
assert_kernel_only whole_1470
assert_kernel_only phase_transition

end
end TetraStereo.Four
