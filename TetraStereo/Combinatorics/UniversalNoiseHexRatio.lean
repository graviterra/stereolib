import TetraStereo.Combinatorics.UniversalNoiseHexEnvelope
import Mathlib.Data.Fin.VecNotation

/-!
# A sharp lower bound independent of the bond-length unit

On the flexible branch the ratio of the largest to the smallest opposite
squared length is minimized at the twist. The extremal ratio decreases
as the common squared two-step span q increases. Thus the largest allowed
q also controls the separation when q is only known within an interval.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.General
noncomputable section

def ratio (q : ℝ) : ℝ := (q+1+k q/2)/(q+1-k q)

variable {q : ℝ} (lo : 1 < q) (hi : q < 3)
include lo hi

theorem ratio_gt_one : 1 < ratio q := by
  rw [ratio, lt_div_iff₀ (show 0 < q+1-k q by linarith only [lo,k_lt lo hi])]
  linarith only [k_pos lo hi]

theorem ratio_twist : ratio q * (q+1-k q) = q+1+k q/2 := by
  exact div_mul_cancel₀ _ (show q+1-k q ≠ 0 by linarith only [lo,k_lt lo hi])

omit hi in
theorem ratio_anti {q' : ℝ} (le : q ≤ q') (top : q' < 3) : ratio q' ≤ ratio q := by
  have hi := le.trans_lt top
  have bot := lo.trans_le le
  have kp := k_pos lo hi
  have kp' := k_pos bot top
  have estimate : 4-2*q < k q := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ k q+4 by linarith only [kp])
    linarith only [k_sq lo hi,mul_pos (sub_pos.mpr lo)
      (show 0 < 4-q by linarith only [hi])]
  have mono : k q' ≤ k q := by
    apply le_of_mul_le_mul_right _ (show 0 < k q + k q' + 2*q' by linarith only [bot,kp,kp'])
    linarith only [k_sq lo hi,k_sq bot top,mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ k q+2*(q+q')-6 by linarith only [estimate,bot])]
  rw [ratio,ratio,div_le_div_iff₀ (show 0 < q'+1-k q' by linarith only [bot,k_lt bot top])
    (show 0 < q+1-k q by linarith only [lo,k_lt lo hi])]
  linarith only [mul_nonneg (sub_nonneg.mpr mono) (show 0 ≤ q+1 by linarith only [lo]),
    mul_nonneg kp.le (sub_nonneg.mpr le)]

variable {a b c : ℝ}

/-- The excess of c over k controls the loss in the largest diagonal.
The slope is strictly larger than the reciprocal of the twist ratio. -/
private theorem slope (ab : 0 ≤ a+b) (asc : a ≤ b) (bsc : b ≤ c) (cap : c < 2*q)
    (line : a*b+b*c+c*a = 0)
    (det : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0) :
    (4*q-k q^2)*(a+k q/2) ≤ 4*q*(c-k q) := by
  obtain ⟨_,_,bp,_,bot,_⟩ := envelope lo hi ab asc bsc cap line det
  have kp := k_pos lo hi
  have cp := kp.trans_le bot
  have up : 2*a+b ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < b+c by linarith only [bp,cp])
    linarith only [line,mul_nonneg bp (sub_nonneg.mpr bsc)]
  have small : 0 ≤ 4*q-k q^2 := by
    linarith only [lo,mul_pos (sub_pos.mpr (k_lt lo hi))
      (show 0 < 2+k q by linarith only [kp])]
  have bound : 0 ≤ c^2-k q^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr bot) (show 0 ≤ c+k q by linarith only [kp,cp])]
  have midC : 4*(3-q)*q^2 = 4*q*c+(4*q-c^2)*(a+b) := by
    linear_combination det + c*line
  have midK : 4*(3-q)*q^2 = 4*q*k q+(4*q-k q^2)*(k q/2) := by
    linear_combination (k q-2*q)/2 * k_sq lo hi
  linarith only [midC,midK,mul_nonneg bound ab,mul_nonpos_of_nonneg_of_nonpos small up]

theorem ratio_sorted (ab : 0 ≤ a+b) (asc : a ≤ b) (bsc : b ≤ c) (cap : c < 2*q)
    (line : a*b+b*c+c*a = 0)
    (det : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0) :
    ratio q * (q+1-c) ≤ q+1-a ∧
    (q+1-a ≤ ratio q * (q+1-c) → a = -k q/2 ∧ b = k q ∧ c = k q) := by
  obtain ⟨base,_,_,bk,bot,_⟩ := envelope lo hi ab asc bsc cap line det
  have kp := k_pos lo hi
  have pos : 0 < 4*q := by linarith only [lo]
  have den : 0 < q+1-k q := by linarith only [lo,k_lt lo hi]
  have num : 0 < q+1+k q/2 := by linarith only [lo,kp]
  have steep : 4*q*(q+1-k q) < (q+1+k q/2)*(4*q-k q^2) := by
    have lim : 0 < 6*q-k q*(q+1+k q/2) := by
      linarith only [lo,mul_pos (sub_pos.mpr (k_lt lo hi))
        (show 0 < q+2+k q/2 by linarith only [lo,kp])]
    linarith only [mul_pos kp lim]
  have estimate := mul_le_mul_of_nonneg_left (slope lo hi ab asc bsc cap line det) num.le
  rw [ratio,div_mul_eq_mul_div,div_le_iff₀ den,le_div_iff₀ den]
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [estimate,mul_le_mul_of_nonneg_right steep.le
      (show 0 ≤ a+k q/2 by linarith only [base])]
  intro reverse
  have eq : a = -k q/2 := by
    apply le_antisymm _ base
    by_contra! bad
    linarith only [estimate,mul_le_mul_of_nonneg_left reverse pos.le,
      mul_lt_mul_of_pos_right steep (show 0 < a+k q/2 by linarith only [bad])]
  have ck : c ≤ k q := by
    apply le_of_mul_le_mul_left _ num
    rw [eq] at reverse
    linarith only [reverse]
  rcases equality lo hi ab (by linarith only [ab,asc,bsc]) (by linarith only [ab,bsc])
    line det (asc.trans bk) bk ck with h|h|h
  · exact h
  · linarith only [h.1,eq,kp]
  linarith only [h.1,eq,kp]

theorem ratio_gap (ab : 0 ≤ a+b) (bc : 0 ≤ b+c) (ca : 0 ≤ c+a)
    (line : a*b+b*c+c*a = 0)
    (det : 4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c = 0)
    (ha : a < q+1) (hb : b < q+1) (hc : c < q+1) :
    let v : Fin 3 → ℝ := ![q+1-a,q+1-b,q+1-c]
    ∃ i j, ratio q * v j ≤ v i := by
  have cap : q+1 < 2*q := by linarith only [lo]
  rcases le_total a b with h|h
  · rcases le_total b c with g|g
    · exact ⟨0,2,(ratio_sorted lo hi ab h g (hc.trans cap) line det).1⟩
    rcases le_total a c with j|j
    · exact ⟨0,1,(ratio_sorted lo hi (show 0 ≤ a+c by linarith only [ca]) j g
        (hb.trans cap) (by linarith only [line]) (by linarith only [det])).1⟩
    exact ⟨2,1,(ratio_sorted lo hi ca j h (hb.trans cap)
      (by linarith only [line]) (by linarith only [det])).1⟩
  rcases le_total a c with g|g
  · exact ⟨1,2,(ratio_sorted lo hi (show 0 ≤ b+a by linarith only [ab]) h g (hc.trans cap)
      (by linarith only [line]) (by linarith only [det])).1⟩
  rcases le_total b c with j|j
  · exact ⟨1,0,(ratio_sorted lo hi bc j g (ha.trans cap)
      (by linarith only [line]) (by linarith only [det])).1⟩
  exact ⟨2,0,(ratio_sorted lo hi (show 0 ≤ c+b by linarith only [bc]) j h (ha.trans cap)
    (by linarith only [line]) (by linarith only [det])).1⟩

assert_kernel_only ratio_gap
assert_kernel_only ratio_sorted
assert_kernel_only ratio_twist
assert_kernel_only ratio_gt_one
assert_kernel_only ratio_anti
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.General
