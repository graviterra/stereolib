import TetraStereo.Combinatorics.UniversalFlipFanPassage
import TetraStereo.Combinatorics.UniversalStereoBands

/-!
# Exact rational comparison of a fan contact at a prescribed diameter

For squared diameter M, squared chords a and b from C, and squared
tip separation d, the circle identity determines the square of
q(d) = M (a + b - d) - 2ab. The supplied side picks its sign. Comparing
q(d) |q(d)| to the signed squares at the two bounds avoids radicals.
Since M is positive, the upper bound gives the lower comparison.

The eager arithmetic meter charges arithmetic, comparisons, selections
and control steps. It excludes validation of the geometric premises,
derivation of the side bit and rational bit complexity.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonCage.Runtime

private def offsetM (M a b : ℚ) : Meter ℚ :=
  ((unitOp (a+b)).localOp (M * ·)).both ((unitOp (2*a)).localOp (· * b)) (· - ·)

private def signedRadM (M a b : ℚ) (pos : Bool) : Meter ℚ :=
  let scale := ((unitOp (if pos then (4 : ℚ) else -4)).localOp (· * a)).localOp (· * b)
  (scale.both (unitOp (M-a)) (· * ·)).both (unitOp (M-b)) (· * ·)

private def boundM (M c t : ℚ) : Meter ℚ :=
  ((unitOp (M*t)).localOp (c - ·)).next fun x =>
    let mag := (unitOp (decide (0 ≤ x))).both (unitOp (-x)) fun p y => if p then x else y
    mag.localOp (x * ·)

/-- Closed band test on squared distance. Either side bit is valid at zero. -/
def gateM (M a b u v : ℚ) (pos : Bool) : Meter Bool :=
  (offsetM M a b).next fun c =>
  (signedRadM M a b pos).next fun r =>
    ((boundM M c v).localOp fun x => decide (x ≤ r)).and
      ((boundM M c u).localOp fun x => decide (r ≤ x))

theorem gateM_steps (M a b u v : ℚ) (pos : Bool) :
    (gateM M a b u v pos).steps = 31 := by rfl

private theorem boundM_out (M c t : ℚ) :
    ((boundM M c t).out : ℝ) = ((c:ℝ)-M*t) * |(c:ℝ)-M*t| := by
  have h : (boundM M c t).out = (c-M*t) * |c-M*t| := by
    rcases le_or_gt 0 (c-M*t) with h | h
    · simp [boundM,Meter.next,Meter.both,Meter.localOp,unitOp,h,abs_of_nonneg h]
    simp [boundM,Meter.next,Meter.both,Meter.localOp,unitOp,h.not_ge,abs_of_neg h]
  rw [h]
  push_cast
  rfl

private theorem contact_square {M a b d : ℝ}
    (circle : M*(4*a*b-(a+b-d)^2) = 4*a*b*d) :
    (M*(a+b-d)-2*a*b)^2 = 4*a*b*(M-a)*(M-b) := by
  linarith only [congrArg (M * ·) circle]

theorem gateM_iff {M a b u v : ℚ} {d : ℝ} {pos : Bool} (hm : 0 < M)
    (circle : (M:ℝ)*(4*(a:ℝ)*b-((a:ℝ)+b-d)^2) = 4*(a:ℝ)*b*d)
    (side : if pos then 0 ≤ (M:ℝ)*((a:ℝ)+b-d)-2*(a:ℝ)*b
      else (M:ℝ)*((a:ℝ)+b-d)-2*(a:ℝ)*b ≤ 0) :
    (gateM M a b u v pos).out = true ↔ d ∈ Set.Icc (u:ℝ) (v:ℝ) := by
  let c : ℝ := (offsetM M a b).out
  have shift : c - M*d = (M:ℝ)*((a:ℝ)+b-d)-2*(a:ℝ)*b := by
    simp only [c,offsetM,Meter.both,Meter.localOp,unitOp]
    push_cast
    ring
  have rad : ((signedRadM M a b pos).out : ℝ) = (c-M*d) * |c-M*d| := by
    rw [shift]
    cases pos <;> simp only [Bool.false_eq_true,↓reduceIte] at side
    · rw [abs_of_nonpos side,mul_neg,← sq,contact_square circle]
      simp [signedRadM,Meter.both,Meter.localOp,unitOp]
    rw [abs_of_nonneg side,← sq,contact_square circle]
    simp [signedRadM,Meter.both,Meter.localOp,unitOp]
  have order (x y : ℝ) : x * |x| ≤ y * |y| ↔ x ≤ y :=
    UniversalStereo.Band.strict_signed.le_iff_le
  have h : 0 < (M:ℝ) := by exact_mod_cast hm
  simp only [gateM,Meter.next,Meter.and,Meter.both,Meter.localOp,Bool.and_eq_true,
    decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ),← Rat.cast_le (K := ℝ),boundM_out,boundM_out,rad,
    order,order,sub_le_sub_iff_left,sub_le_sub_iff_left,mul_le_mul_iff_right₀ h,
    mul_le_mul_iff_right₀ h,Set.mem_Icc,and_comm]

assert_kernel_only gateM_steps
assert_kernel_only gateM_iff

/-- The first pair of roots is 1/3 and 3. The next two cases check the
coalesced root with both bit values. The final inputs have roots
1 ± √3/2, with the smaller root strictly between 1/8 and 1/6. -/
theorem gateM_replay :
    (gateM 3 1 2 (1/3) (1/3) true).out = true ∧
    (gateM 3 1 2 (1/3) (1/3) false).out = false ∧
    (gateM 3 1 2 3 3 false).out = true ∧
    (gateM 3 3 2 1 1 true).out = true ∧
    (gateM 3 3 2 1 1 false).out = true ∧
    (gateM 2 1 (1/2) (1/8) (1/6) true).out = true ∧
    (gateM 2 1 (1/2) (1/8) (1/6) false).out = false ∧
    (gateM 2 1 (1/2) (1/6) (1/8) true).out = false := by
  decide +kernel

assert_kernel_only gateM_replay

end TetraStereo.Combinatorics.Universal.Flip.Fan
