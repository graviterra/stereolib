import TetraStereo.Combinatorics.FourLawSZTests

/-! Automatic registration in the rotation argument, without modular moment assumptions. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool}

theorem sparse_test (hp : Odd p) (large : 9 < p)
    (two : pairFourier (ones v) 2 ≠ 0) (four : pairFourier (ones v) 4 ≠ 0)
    (extra : pairFourier (ones v) 6 ≠ 0 ∨ pairFourier (ones v) 8 ≠ 0) : PairTest v := by
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  have nz (n : ℕ) (hn : 0 < n) (lt : n < p-1) : mode p n ≠ 0 := by
    intro e
    apply mode_pos_nontrivial g hg n hn lt
    rw [e,AddChar.zero_apply]
  have h₁ := negative_live 2 (nz 2 (by decide) (by omega)) two
  have h₂ := negative_live 4 (nz 4 (by decide) (by omega)) four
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
  rcases extra with h|h
  · left
    refine ⟨1,?_⟩
    unfold mode
    rw [← mul_smul]
    exact negative_live 6 (nz 6 (by decide) (by omega)) h
  right
  refine ⟨1,?_⟩
  unfold mode
  rw [← mul_smul]
  exact negative_live 8 (nz 8 (by decide) (by omega)) h

theorem rotation_test (hp : Odd p) (large : 9 < p) {d : ℕ} (hd : 6 ≤ d)
    (holes : ∀ n, Even n → 0 < n → n ≤ 8 → pairFourier (ones v) n = 0 → d ∣ n) :
    PairTest v := by
  have small (n : ℕ) (lo : 0 < n) (hi : n ≤ 4) : ¬d ∣ n :=
    fun a => hi.not_gt (lt_of_lt_of_le (by omega : 4 < d) (Nat.le_of_dvd lo a))
  apply sparse_test hp large
    (fun e => small 2 (by decide) (by decide) (holes 2 (by decide) (by decide) (by decide) e))
    (fun e => small 4 (by decide) (by decide) (holes 4 (by decide) (by decide) (by decide) e))
  by_contra! bad
  have a := holes 6 (by decide) (by decide) (by decide) bad.1
  have b := holes 8 (by decide) (by decide) (by decide) bad.2
  exact small 2 (by decide) (by decide) ((Nat.dvd_add_right a).mp b)

theorem rotation_align {w : ZMod p → Bool} (tie : Tie6 v w)
    (hp : Odd p) (large : 9 < p) {d : ℕ} (hd : 6 ≤ d)
    (holes : ∀ n, Even n → 0 < n → n ≤ 8 → pairFourier (ones v) n = 0 → d ∣ n) :
    ∃ a, profile w = fun t => profile v (a+t) := by
  rcases rotation_test hp large hd holes with ⟨ho,shape⟩|⟨g,s,hg,hs⟩
  · exact Completion.shaped_align hp ho shape tie
  exact Binary.wide_align hg (Binary.profile_rat v) (Binary.profile_rat w)
      (Binary.profile_deck tie) hs

assert_kernel_only sparse_test
assert_kernel_only rotation_test
assert_kernel_only rotation_align
#print axioms rotation_align
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
