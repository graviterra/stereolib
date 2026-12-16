import TetraStereo.Combinatorics.FourCycle
import TetraStereo.Combinatorics.UniversalRecoverCriticalTable
import TetraStereo.Combinatorics.UniversalRecoverThree

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

open Combinatorics.Universal.Recover Combinatorics.Universal.Recover.Intrinsic
open Combinatorics.Universal.Recover.Critical
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem fourSystem : System (210*m) label := by
  have s : ∀ p, label p → 2 ≤ p ∧ p.Prime ∧ p ∣ 210 := by
    intro p h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  exact ⟨fun p h => ⟨(s p h).1,dvd_trans (s p h).2.2 (dvd_mul_right _ _)⟩,
    fun p q hp hq a => (Nat.coprime_primes (s p hp).2.1 (s q hq).2.1).mpr a.ne⟩

omit [NeZero m] in
theorem safe_iff (e : ℕ) : Safe (210*m) label e ↔ e < 30*m := by
  constructor
  · intro f
    have a := f 5 7 (by unfold label; omega) (by unfold label; omega) (by decide)
    unfold gap at a
    omega
  intro b p q hp hq lt
  unfold gap
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> omega

theorem four_exact (e : ℕ) :
    Reads label e (tape (fourSystem (m := m))) ↔ e < 30*m :=
  (sharp_period fourSystem e).1.trans (safe_iff e)

theorem all_information (e : ℕ) :
    Reads label e (id : (ZMod (210*m) → Bool) → _) ↔ e < 30*m :=
  (sharp_period fourSystem e).2.symm.trans (four_exact e)

/-- Infinite separation from all histories. The words need not share a damaged state. -/
theorem beyond_history (k : ℕ) [NeZero k] :
    Reads label (210*k-1) (tape (fourSystem (m := 7*k))) ∧
    ¬ Reads label (204*k) (traffic (n := 210*(7*k))) := by
  constructor
  · rw [four_exact]; have := NeZero.pos k; omega
  rintro ⟨d,ok⟩
  have size : 210*(7*k) = 3*k*490 := by ring
  have impossible := Collision.Full.impossible Collision.Full.twelve size
  apply impossible
  refine ⟨d,?_⟩
  intro p w h hw c
  apply ok p (pulse p) w _ hw.2.2
  · rwa [show 204*k = 3*k*68 by ring]
  · simp only [List.mem_cons,List.not_mem_nil] at h
    rcases h with e|e|f
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · contradiction

assert_kernel_only four_exact
assert_kernel_only beyond_history

end
end TetraStereo.Four
