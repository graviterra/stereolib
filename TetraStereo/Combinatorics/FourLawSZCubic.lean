import TetraStereo.Combinatorics.FourLawSZTriangleRecover
import TetraStereo.Combinatorics.FourLawSZTests

/-! Combine the cubic obstruction with the degree-eight and higher tests. -/


namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool}

theorem automatic_eight (hp : Odd p) (large : 9 < p)
    (two : Midpoint.B (ones v) 2 ≠ 0) (four : Midpoint.B (ones v) 4 ≠ 0)
    (eight : pairFourier (ones v) 8 ≠ 0) : PairTest v := by
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  have nz (n : ℕ) (hn : 0 < n) (lt : n < p-1) : mode p n ≠ 0 := by
    intro e
    apply mode_pos_nontrivial g hg n hn lt
    rw [e,AddChar.zero_apply]
  have h₁ := positive_live 2 (by decide) (nz 2 (by decide) (by omega)) two
  have h₂ := positive_live 4 (by decide) (nz 4 (by decide) (by omega)) four
  have h₃ := negative_live 8 (nz 8 (by decide) (by omega)) eight
  right
  refine ⟨g,mode p 2,hg,Binary.SparseSupport.widen ⟨?_,⟨1,h₁⟩,?_,?_⟩⟩
  · rw [mode_two_order hp g hg]
    exact Binary.pair_period hp
  · intro _
    refine ⟨1,?_⟩
    unfold mode
    rw [← mul_smul]
    exact h₂
  intro _
  right
  refine ⟨1,?_⟩
  unfold mode
  rw [← mul_smul]
  exact h₃


/-- When the sixth frequency vanishes the eighth supplies alignment
and a cubic moment test can exclude the degree-six discrepancy. -/
theorem cubic_six (hp : Odd p) (bound : 2*(ones v).card < p)
    (two : Midpoint.B (ones v) 2 ≠ 0) (four : Midpoint.B (ones v) 4 ≠ 0)
    (test : ∀ a : ZMod p, let X := move (ones v) a
      (∑ b ∈ X, b) = 0 → CubicTest X)
    (eight : pairFourier (ones v) 8 ≠ 0) (ten : pairFourier (ones v) 10 ≠ 0)
    (cover : ∀ n, Even n → 12 ≤ n → n ≤ 2*(ones v).card → pairFourier (ones v) n = 0 →
      pairFourier (ones v) (n+2) ≠ 0 ∧ pairFourier (ones v) (n+4) ≠ 0)
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  by_cases h : (ones v).card ≤ 6
  · exact minority (by decide) (by decide) (.inl h)
  apply six_test hp (automatic_eight hp (by omega) two four eight) (by omega) bound _ w
  intro a ca Y ct pc ce
  have vis (n : ℕ) (hn : 0 < n) (nz : pairFourier (ones v) n ≠ 0) :=
    move_active (specialize p) a (realized hn nz)
  refine by_cubic (specialize p) ct pc ce (by rwa [move_B]) (by rwa [move_B])
    (test a ca) (vis _ (by decide) eight) (vis _ (by decide) ten) ?_
  intro n ev lo hi miss
  rw [move_size] at hi
  have c := cover n ev lo hi (not_ne_iff.mp (mt (vis n (by omega)) miss))
  exact ⟨vis _ (by omega) c.1,vis _ (by omega) c.2⟩

assert_kernel_only automatic_eight
assert_kernel_only cubic_six
#print axioms cubic_six
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
