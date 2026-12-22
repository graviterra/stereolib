import TetraStereo.Combinatorics.FourLawSZTriangleTwelve
import TetraStereo.Combinatorics.FourLawSZCubic

namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool}

/-- When the sixth frequency vanishes the eighth supplies alignment
and a cubic moment test can exclude the degree-six discrepancy. -/
theorem residual_six (hp : Odd p) (bound : 2*(ones v).card < p)
    (two : Midpoint.B (ones v) 2 ≠ 0) (four : Midpoint.B (ones v) 4 ≠ 0)
    (test : ∀ a : ZMod p, let X := move (ones v) a
      (∑ b ∈ X, b) = 0 → cubicResidual X ≠ 0)
    (eight : pairFourier (ones v) 8 ≠ 0) (ten : pairFourier (ones v) 10 ≠ 0)
    (twelve : pairFourier (ones v) 12 ≠ 0)
    (cover : ∀ n, Even n → 14 ≤ n → n ≤ 2*(ones v).card → pairFourier (ones v) n = 0 →
      pairFourier (ones v) (n+2) ≠ 0 ∧ pairFourier (ones v) (n+4) ≠ 0)
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  by_cases h : (ones v).card ≤ 6
  · exact minority (by decide) (by decide) (.inl h)
  apply six_test hp (automatic_eight hp (by omega) two four eight) (by omega) bound _ w
  intro a ca Y ct pc ce
  have vis (n : ℕ) (hn : 0 < n) (nz : pairFourier (ones v) n ≠ 0) :=
    move_active (specialize p) a (realized hn nz)
  refine by_cubic_residual (specialize p) ct pc ce (by rwa [move_B]) (by rwa [move_B])
    (test a ca) (vis _ (by decide) eight) (vis _ (by decide) ten) (vis _ (by decide) twelve) ?_
  intro n ev lo hi miss
  rw [move_size] at hi
  have c := cover n ev lo hi (not_ne_iff.mp (mt (vis n (by omega)) miss))
  exact ⟨vis _ (by omega) c.1,vis _ (by omega) c.2⟩

assert_kernel_only residual_six
#print axioms residual_six
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
