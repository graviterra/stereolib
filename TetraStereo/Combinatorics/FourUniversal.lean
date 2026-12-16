import TetraStereo.Combinatorics.FourSparse

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Combinatorics.Universal.Recover Combinatorics.Universal.Recover.Intrinsic
variable {P : ℕ → Prop} {e : ℕ}

theorem pulse_divisor {d : ℕ} (h : 2 ≤ d) (hp : 2 ≤ p) (dp : d ∣ p) :
    Word p (pulse d) := by
  refine ⟨fun i => by simp [pulse,Nat.mod_mod_of_dvd _ dp],?_⟩
  have t := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < p) dp) (by omega)
  have b := Nat.div_mul_cancel dp
  have a := weight_repeat (word_pulse h) (p/d)
  rw [b,weight_pulse h,mul_one] at a
  rw [a]
  exact ⟨t,by nlinarith⟩

/-- If two labels have a nontrivial common divisor, one undamaged word already
    realizes both promises. This uses block lengths, not mandatory least periods. -/
theorem independence {R : Type} {f : (ZMod n → Bool) → R}
    (valid : ∀ p, P p → 2 ≤ p ∧ p ∣ n) (h : Reads P e f) : System n P := by
  refine ⟨valid,?_⟩
  intro p q hp hq pq
  obtain ⟨d,correct⟩ := h
  have pos := Nat.gcd_pos_of_pos_left q (by have := (valid p hp).1; omega : 0 < p)
  show Nat.gcd p q = 1
  by_contra bad
  have a : 2 ≤ Nat.gcd p q := by omega
  let z := pulse (Nat.gcd p q)
  have fit : Close z (Defect.register n z) e :=
    (close_register _ _ _).mpr (by simp [mismatch])
  have u := correct p z _ hp (pulse_divisor a (valid p hp).1 (Nat.gcd_dvd_left _ _)) fit
  have v := correct q z _ hq (pulse_divisor a (valid q hq).1 (Nat.gcd_dvd_right _ _)) fit
  exact pq.ne (u.symm.trans v)

/-- A fixed collection of four-site parity counts works simultaneously for
    every family of admissible block lengths and every symmetric error budget.
    The observations have no dependency on the candidate list. -/
theorem universal_four (valid : ∀ p, P p → 2 ≤ p ∧ p ∣ n) (e : ℕ) :
    (Reads P e (parityCounts (n := n) 4) ↔ System n P ∧ Safe n P e) ∧
    (Reads P e (parityCounts (n := n) 4) ↔
      Reads P e (id : (ZMod n → Bool) → _)) := by
  have necessary {R : Type} {f : (ZMod n → Bool) → R}
      (h : Reads P e f) : System n P ∧ Safe n P e :=
    ⟨independence valid h,required (independence valid h) h⟩
  have enough (h : System n P ∧ Safe n P e) :
      Reads P e (parityCounts (n := n) 4) := (parity_sharp h.1 e).mpr h.2
  exact ⟨⟨necessary,enough⟩,⟨fun h => (sharp_period (necessary h).1 e).2.mp
    (decode (necessary h).1 (necessary h).2),fun h => enough (necessary h)⟩⟩

assert_kernel_only universal_four

end
end TetraStereo.Four
