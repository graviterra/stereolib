import TetraStereo.Combinatorics.FourLawCycSix
import TetraStereo.Combinatorics.FourLawPublication

/-! The nonzero-step version of the symmetric-ring theorem. -/
namespace TetraStereo.Four.PrimeRing
open Law Law.Spectral Law.Spectral.Split.Fourfold
noncomputable section

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {x v : ZMod p → Bool}
    {u g : ZMod p} {η : ℂ}

/-- A single centred view of the reference witnesses all hypotheses.
The rival can be any binary word. -/
theorem six_symmetric (hp : Odd p) (view : x ∈ views v)
    (test : Binary.Cyclic.Symmetric x u g n η) (w : ZMod p → Bool) :
    movingCounts 6 v = movingCounts 6 w ↔ v ∈ views w := by
  rw [no_zero_step (by decide),no_zero_step (by decide)]
  exact Binary.Cyclic.six_offsets hp view test w

assert_kernel_only six_symmetric
#print axioms six_symmetric

end
end TetraStereo.Four.PrimeRing
