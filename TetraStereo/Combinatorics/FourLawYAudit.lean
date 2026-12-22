import TetraStereo.Combinatorics.FourLawYSixteen

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

/-- Counting the true bits with an odd number of offsets is sensitive
to the color choice. The existing countBits toggles on false bits. -/
def fiveRaw (v : ZMod 11 → Bool) :=
  countBits [0,1,2,3,6] (flip v)

def fiveUnordered (v : ZMod 11 → Bool) :=
  min (fiveRaw v) (fiveRaw (flip v))

theorem odd_counts :
    fiveRaw Eleven.x = 63 ∧ fiveRaw Eleven.y = 47 ∧
    fiveRaw (flip Eleven.x) = 58 ∧ fiveRaw (flip Eleven.y) = 74 := by
  decide +kernel

/-- Even the smaller of the two color-dependent counts can distinguish
the eleven-site pair. That statistic is outside the budget-five record. -/
theorem scanner_boundary :
    record 5 Eleven.x = record 5 Eleven.y ∧
    scans 5 Eleven.x = scans 5 Eleven.y ∧
    fiveUnordered Eleven.x = 58 ∧ fiveUnordered Eleven.y = 47 ∧
    countBits [0,1,2,3,5,6] Eleven.x = 52 ∧ countBits [0,1,2,3,5,6] Eleven.y = 68 := by
  obtain ⟨a,b,c,d⟩ := odd_counts
  refine ⟨Eleven.equal_five,complete_record.mp Eleven.equal_five,?_,?_,Eleven.witness⟩
  · rw [fiveUnordered,a,c];decide
  rw [fiveUnordered,b,d];decide

theorem no_decoder : ¬ ∃ f : (Offsets 11 5 → ℝ) → ℕ,
    ∀ x : ZMod 11 → Bool, f (scans 5 x) = fiveUnordered x := by
  rintro ⟨f,h⟩
  have eq := congrArg f scanner_boundary.2.1
  rw [h,h,scanner_boundary.2.2.1,scanner_boundary.2.2.2.1] at eq
  contradiction

/-- One bound for all primes, with an infinite set needing at least six. -/
theorem prime_range_checked :
    (∀ p : ℕ, [Fact p.Prime] → orderAt p ≤ 16) ∧
    Set.Infinite {p : ℕ | ∃ h : p.Prime, letI : Fact p.Prime := ⟨h⟩; 6 ≤ orderAt p} :=
  ⟨fun p _ => sixteen p,Anchor.Resolve.Seven.Decagon.infinitely_many⟩

assert_kernel_only odd_counts
assert_kernel_only scanner_boundary
assert_kernel_only no_decoder
assert_kernel_only prime_range_checked
#print axioms scanner_boundary
#print axioms no_decoder
#print axioms prime_range_checked

end
end TetraStereo.Four.Law.Spectral.Split
