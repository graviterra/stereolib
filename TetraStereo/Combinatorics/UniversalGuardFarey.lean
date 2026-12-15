import TetraStereo.Combinatorics.UniversalGuardRadix

/-! # An integer certificate excluding all smaller decimal grids

When two exponent vectors form a lattice basis and their respective
ratios straddle one, every intermediate ratio needs at least the sum
of the two first coordinates. The test uses no logarithm estimates.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge

def ratio (a b : ℤ) : ℝ := (2:ℝ)^a / (5:ℝ)^b

theorem compose (a b c d i j : ℤ) :
    ratio (a*i+c*j) (b*i+d*j) = ratio a b ^ i * ratio c d ^ j := by
  unfold ratio
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_add₀ (by norm_num : (5:ℝ) ≠ 0),
    zpow_mul,zpow_mul,zpow_mul,zpow_mul,div_zpow,div_zpow,div_mul_div_comm]

theorem mediant {a b c d A B : ℤ} (ha : 0 < a) (hc : 0 < c)
    (det : b*c-a*d = 1) (left : ratio a b < 1) (right : 1 < ratio c d)
    (pos : 0 < A) (l : ratio a b < ratio A B) (h : ratio A B < ratio c d) :
    a + c ≤ A := by
  let i := c*B-d*A
  let j := b*A-a*B
  have first : a*i+c*j = A := by
    unfold i j
    linarith only [congrArg (fun x : ℤ => x*A) det]
  have second : b*i+d*j = B := by
    unfold i j
    linarith only [congrArg (fun x : ℤ => x*B) det]
  have eq := compose a b c d i j
  rw [first,second] at eq
  rw [eq] at l h
  have p : 0 < ratio a b := by unfold ratio; positivity
  have f := zpow_right_anti₀ p left.le
  have g := zpow_right_mono₀ right.le
  have ip : 1 ≤ i := by
    by_contra! e
    have np : i ≤ 0 := by omega
    have jp : 1 ≤ j := by
      by_contra! v
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le np,
        mul_nonpos_of_nonneg_of_nonpos hc.le (show j ≤ 0 by omega)]
    have k : 1 ≤ ratio a b ^ i := by simpa using f np
    have z : ratio c d ≤ ratio c d ^ j := by simpa using g jp
    exact h.not_ge (z.trans (le_mul_of_one_le_left (by positivity) k))
  have jp : 1 ≤ j := by
    by_contra! e
    have k : ratio a b ^ i ≤ ratio a b := by simpa using f ip
    have z : ratio c d ^ j ≤ 1 := by simpa using g (show j ≤ 0 by omega)
    exact l.not_ge ((mul_le_of_le_one_right (by positivity) z).trans k)
  nlinarith [mul_le_mul_of_nonneg_left ip ha.le,mul_le_mul_of_nonneg_left jp hc.le]

theorem shield {a b c d : ℤ} {L : ℝ} (ha : 0 < a) (hc : 0 < c)
    (det : b*c-a*d = 1) (small : L < 1) (pos : 0 < L)
    (left : ratio a b < L) (right : 1/L < ratio c d)
    {r : ℝ} (lo : L ≤ r) (hi : r < 1)
    {A B : ℤ} (active : 0 < A) (eq : r = ratio A B ∨ r⁻¹ = ratio A B) :
    a+c ≤ A := by
  have k : 1 < 1/L := (lt_div_iff₀ pos).mpr (by linarith)
  apply mediant (B:=B) ha hc det (left.trans small) (k.trans right) active
  · rcases eq with e|e
    · exact (left.trans_le lo).trans_eq e
    rw [← e,← one_div]
    exact (left.trans small).trans ((lt_div_iff₀ (pos.trans_le lo)).mpr (by linarith))
  rcases eq with e|e
  · exact e.symm.trans_lt (hi.trans (k.trans right))
  rw [← e,← one_div]
  exact (one_div_le_one_div_of_le pos lo).trans_lt right

assert_kernel_only compose
assert_kernel_only mediant
assert_kernel_only shield
end TetraStereo.Combinatorics.Universal.Guard.Bridge
