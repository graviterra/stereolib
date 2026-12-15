import TetraStereo.Combinatorics.UniversalContactLift
import TetraStereo.Combinatorics.UniversalContactEvent

/-!
# The two continuous tip-separation branches

The product of the two orientations selects the sign in the circle
equation. At a flat tip either sign gives the same separation. The
upper clamp extends the formula continuously to the real line while
leaving every parameter in the prescribed band unchanged.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip

noncomputable def branch (H a b : ℝ) (pos : Bool) (s : ℝ) : ℝ :=
  let M := 4 - min H s
  let y := Real.sqrt (4*a*b*(M-a)*(M-b))
  a+b - (2*a*b + (if pos then y else -y))/M

theorem branch_cont {H : ℝ} (hH : H < 4) (a b : ℝ) (pos : Bool) :
    Continuous (branch H a b pos) := by
  have nz (s : ℝ) : 4 - min H s ≠ 0 := (sub_pos.mpr ((min_le_left H s).trans_lt hH)).ne'
  unfold branch
  apply Continuous.sub continuous_const
  apply Continuous.div _ _ nz
  · cases pos <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  fun_prop

variable {s H a b : ℝ} {pos : Bool}

theorem branch_offset (a b : ℝ) (pos : Bool) (cap : s ≤ H) (ht : H < 4) :
    (4-s)*(a+b-branch H a b pos s)-2*a*b =
      if pos then Real.sqrt (4*a*b*(4-s-a)*(4-s-b))
      else -Real.sqrt (4*a*b*(4-s-a)*(4-s-b)) := by
  have hm := (sub_pos.mpr (cap.trans_lt ht)).ne'
  simp only [branch,min_eq_right cap,sub_sub_cancel,mul_div_cancel₀ _ hm,add_sub_cancel_left]

theorem branch_side (a b : ℝ) (pos : Bool) (cap : s ≤ H) (ht : H < 4) :
    Marked pos ((4-s)*(a+b-branch H a b pos s)-2*a*b) := by
  rw [branch_offset a b pos cap ht]
  cases pos <;> simp [Marked,Real.sqrt_nonneg]

private theorem signed_offset {d x y : ℝ} (hs : 0 < s)
    (circle : (4-s)*(4*a*b-(a+b-d)^2) = 4*a*b*d)
    (id : s*((4-s)*(a+b-d)-2*a*b) = 8*x*y) (side : Marked pos (x*y)) :
    (4-s)*(a+b-d)-2*a*b =
      if pos then Real.sqrt (4*a*b*(4-s-a)*(4-s-b))
      else -Real.sqrt (4*a*b*(4-s-a)*(4-s-b)) := by
  have sq : ((4-s)*(a+b-d)-2*a*b)^2 = 4*a*b*(4-s-a)*(4-s-b) := by
    linarith only [congrArg ((4-s) * ·) circle]
  rw [← sq,Real.sqrt_sq_eq_abs]
  rw [mul_assoc (8:ℝ)] at id
  cases pos
  · have nonpos : (4-s)*(a+b-d)-2*a*b ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hs
      rw [id]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) side
    simp [abs_of_nonpos nonpos]
  have nonneg : 0 ≤ (4-s)*(a+b-d)-2*a*b := by
    apply nonneg_of_mul_nonneg_right _ hs
    rw [id]
    exact mul_nonneg (by norm_num) side
  simp [abs_of_nonneg nonneg]

theorem branch_eq {J : Type} {p : Fin 3 ⊕ J → V} {i j : J}
    (x : Fits s a (p ∘ cell i)) (y : Fits s b (p ∘ cell j))
    (hs : 0 < s) (cap : s ≤ H) (ht : H < 4)
    (side : Marked pos (orient (p ∘ cell i) * orient (p ∘ cell j))) :
    branch H a b pos s = sepSq p i j := by
  have lt := cap.trans_lt ht
  have eq := signed_offset hs (pair_circle x y hs lt) (pair_identity x y) side
  have h := (branch_offset a b pos cap ht).trans eq.symm
  apply mul_left_cancel₀ (sub_pos.mpr lt).ne'
  unfold sepSq
  linarith only [h]

assert_kernel_only branch_cont
assert_kernel_only branch_offset
assert_kernel_only branch_side
assert_kernel_only branch_eq

end TetraStereo.Combinatorics.Universal.Flip.Fan
