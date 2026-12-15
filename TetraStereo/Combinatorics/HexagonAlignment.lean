import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-!
# Alignment of two hexagons sharing the two-edge path A–X–B

Choose X as the origin and write A = a, B = b. The two pairs of next
sites are U = a + p, V = b + q and W = a + r, Y = b + s. Only the
squared spans UV and WY are needed from the opposite ends of the rings.
All arguments hold in any real inner product space.
-/

namespace TetraStereo.Combinatorics.HexagonAlignment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared disagreement of the two pairs of steps and their sums. -/
noncomputable def residual (a b p q r s : E) : ℝ :=
  ‖p - q‖ ^ 2 + ‖r - s‖ ^ 2 +
  ‖(p + r) - (a + b)‖ ^ 2 + ‖(q + s) - (a + b)‖ ^ 2

/-- Sum of the two squared spans, UV and WY. -/
noncomputable def spans (a b p q r s : E) : ℝ :=
  ‖(a + p) - (b + q)‖ ^ 2 + ‖(a + r) - (b + s)‖ ^ 2

/-- No metric conditions are needed for the cancellation. -/
theorem alignment_identity (a b p q r s : E) :
    residual a b p q r s =
    spans a b p q r s + ‖(p + r) - (a + a)‖ ^ 2 +
    ‖(q + s) - (b + b)‖ ^ 2 - 4 * ‖a - b‖ ^ 2 := by
  simp only [residual, spans, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

/-- Express the weighted sum of three rays p, r, −a in local distances. -/
theorem triad_identity (a p r : E) :
    ‖(p + r) - (a + a)‖ ^ 2 =
    4 * ‖p‖ ^ 2 + 4 * ‖r‖ ^ 2 + 8 * ‖a‖ ^ 2 -
    ‖p - r‖ ^ 2 - 2 * ‖p + a‖ ^ 2 - 2 * ‖r + a‖ ^ 2 := by
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

/-- Unit rays p, r, −a with tetrahedral angles. -/
theorem ideal_triad {a p r : E}
    (ha : ‖a‖ ^ 2 = 1) (hp : ‖p‖ ^ 2 = 1) (hr : ‖r‖ ^ 2 = 1)
    (hpr : ‖p - r‖ ^ 2 = 8 / 3) (hpa : ‖p + a‖ ^ 2 = 8 / 3)
    (hra : ‖r + a‖ ^ 2 = 8 / 3) :
    ‖(p + r) - (a + a)‖ ^ 2 = 8 / 3 := by
  linarith only [triad_identity a p r, ha, hp, hr, hpr, hpa, hra]

omit [InnerProductSpace ℝ E] in
theorem aligned_of_nonpos {a b p q r s : E} (h : residual a b p q r s ≤ 0) :
    p = q ∧ r = s ∧ p + r = a + b := by
  unfold residual at h
  refine ⟨?_, ?_, ?_⟩ <;>
    apply sub_eq_zero.mp <;> apply norm_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    linarith only [h, sq_nonneg ‖p - q‖, sq_nonneg ‖r - s‖,
      sq_nonneg ‖(p + r) - (a + b)‖, sq_nonneg ‖(q + s) - (a + b)‖]

/-- Under ideal local conditions, the total opposite span determines alignment. -/
theorem ideal_alignment {a b p q r s : E}
    (hab : ‖a - b‖ ^ 2 = 8 / 3)
    (ha : ‖(p + r) - (a + a)‖ ^ 2 = 8 / 3)
    (hb : ‖(q + s) - (b + b)‖ ^ 2 = 8 / 3) :
    spans a b p q r s = 16 / 3 ↔ p = q ∧ r = s ∧ p + r = a + b := by
  constructor
  · intro h
    apply aligned_of_nonpos (a := a) (b := b) (p := p) (q := q) (r := r) (s := s)
    linarith only [alignment_identity a b p q r s, h, ha, hb, hab]
  · rintro ⟨rfl, rfl, _⟩
    unfold spans
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, hab]
    ring

/-- One-sided squared length bounds at the center of a triad. -/
structure Triad (a p r : E) : Prop where
  xa : ‖a‖ ^ 2 ≤ 1
  ap : ‖p‖ ^ 2 ≤ 1
  ar : ‖r‖ ^ 2 ≤ 1
  pr : 8 / 3 ≤ ‖p - r‖ ^ 2
  pa : 8 / 3 ≤ ‖p + a‖ ^ 2
  ra : 8 / 3 ≤ ‖r + a‖ ^ 2

theorem Triad.bound {a p r : E} (h : Triad a p r) :
    ‖(p + r) - (a + a)‖ ^ 2 ≤ 8 / 3 := by
  linarith only [triad_identity a p r, h.xa, h.ap, h.ar, h.pr, h.pa, h.ra]

/-- With six upper and seven lower squared length bounds, the excess of
the two opposite spans still controls every term of the residual. -/
theorem residual_bound {a b p q r s : E}
    (hab : 8 / 3 ≤ ‖a - b‖ ^ 2) (ha : Triad a p r) (hb : Triad b q s) :
    residual a b p q r s + 16 / 3 ≤ spans a b p q r s := by
  linarith only [alignment_identity a b p q r s, ha.bound, hb.bound, hab]

theorem alignment_of_bounds {a b p q r s : E}
    (hab : 8 / 3 ≤ ‖a - b‖ ^ 2) (ha : Triad a p r) (hb : Triad b q s)
    (h : spans a b p q r s ≤ 16 / 3) :
    p = q ∧ r = s ∧ p + r = a + b := by
  apply aligned_of_nonpos (a := a) (b := b) (p := p) (q := q) (r := r) (s := s)
  linarith only [residual_bound hab ha hb, h]

assert_kernel_only alignment_identity
assert_kernel_only triad_identity
assert_kernel_only ideal_triad
assert_kernel_only aligned_of_nonpos
assert_kernel_only ideal_alignment
assert_kernel_only Triad.bound
assert_kernel_only residual_bound
assert_kernel_only alignment_of_bounds

end TetraStereo.Combinatorics.HexagonAlignment
