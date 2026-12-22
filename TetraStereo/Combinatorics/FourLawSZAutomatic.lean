import TetraStereo.Combinatorics.FourLawSZSpectrum
import TetraStereo.Combinatorics.FourLawSZReduceOrder
import TetraStereo.Combinatorics.FourLawSZBounds

/-! The neighbor theorem supplies its own registration. Pair moments at
two and four force the first two modes. The test at six supplies the third. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Midpoint Reduction Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool}

theorem signed_formula (v : ZMod p → Bool) (d : Steps p) :
    4 * (pairs (ones v) d.toMul.val : ℂ) =
      profile v d 1 + (4 * (wt v : ℂ) - p) := by
  have e := change_step v 1 1 d.toMul
  rw [mul_one,one_mul] at e
  have h := pair_formula v d.toMul.val
  rw [← e] at h
  unfold profile
  rw [← add_sub_assoc]
  exact_mod_cast h

theorem signed_live (s : AddChar (Steps p) ℂ) (nontriv : s ≠ 0)
    (det : ∑ d, s d * (pairs (ones v) d.toMul.val : ℂ) ≠ 0) :
    coeff (profile v) s 1 ≠ 0 := by
  have h : 4 * (∑ d, s d * (pairs (ones v) d.toMul.val : ℂ)) = coeff (profile v) s 1 := by
    rw [mul_sum]
    simp_rw [mul_left_comm (4:ℂ) (s _),signed_formula,mul_add]
    rw [sum_add_distrib,← sum_mul,AddChar.sum_eq_ite,if_neg nontriv,zero_mul,add_zero]
    rfl
  rw [← h]
  exact mul_ne_zero (by norm_num) det

theorem positive_live (n : ℕ) (np : 0 < n) (ns : mode p n ≠ 0)
    (h : Midpoint.B (ones v) n ≠ 0) : coeff (profile v) (mode p n) 1 ≠ 0 := by
  apply signed_live _ ns
  intro bad
  apply h
  rw [B_orbit,steps_sum _ (by rw [zero_pow np.ne',zero_mul])]
  exact descend n (fun d => pairs (ones v) d.toMul.val) bad

theorem negative_live (n : ℕ) (ns : mode p n ≠ 0) (h : pairFourier (ones v) n ≠ 0) :
    coeff (profile v) (mode p n) 1 ≠ 0 := by
  have z : -(mode p n) ≠ 0 := by
    intro a
    apply ns
    have e := add_neg_cancel (mode p n)
    rwa [a,add_zero] at e
  have m := signed_live (v:=v) _ z (by exact h)
  have e := (Binary.profile_rat v).neg _ _ m
  rwa [neg_neg] at e


theorem automatic (hp : Odd p) (large : 7 < p)
    (two : Midpoint.B (ones v) 2 ≠ 0) (four : Midpoint.B (ones v) 4 ≠ 0)
    (six : pairFourier (ones v) 6 ≠ 0) : PairTest v := by
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  have nz (n : ℕ) (hn : 0 < n) (lt : n < p-1) : mode p n ≠ 0 := by
    intro e
    apply mode_pos_nontrivial g hg n hn lt
    rw [e,AddChar.zero_apply]
  have h₁ := positive_live 2 (by decide) (nz 2 (by decide) (by omega)) two
  have h₂ := positive_live 4 (by decide) (nz 4 (by decide) (by omega)) four
  have h₃ := negative_live 6 (nz 6 (by decide) (by omega)) six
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
  left
  refine ⟨1,?_⟩
  unfold mode
  rw [← mul_smul]
  exact h₃

/-- A frequency-only test on the given minority set. No phase, alignment,
rank, symmetry, shape of p-1 or rival-dependent assumptions. -/
theorem automatic_six (hp : Odd p) (bound : 2*(ones v).card < p)
    (two : Midpoint.B (ones v) 2 ≠ 0) (four : Midpoint.B (ones v) 4 ≠ 0)
    (six : pairFourier (ones v) 6 ≠ 0)
    (cover : ∀ n, Even n → 8 ≤ n → n ≤ 2*(ones v).card → pairFourier (ones v) n = 0 →
      pairFourier (ones v) (n+2) ≠ 0 ∧ pairFourier (ones v) (n+4) ≠ 0)
    (w : ZMod p → Bool) : parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  by_cases h : (ones v).card ≤ 6
  · exact minority (by decide) (by decide) (.inl h)
  exact frequency_six v hp (automatic hp (by omega) two four six)
    (by omega) bound two four six cover w

assert_kernel_only automatic
assert_kernel_only automatic_six
#print axioms automatic_six
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
