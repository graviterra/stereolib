import Mathlib.Tactic.LinearCombination
import TetraStereo.Combinatorics.HexagonStrip

/-!
# Forced recurrence along a carbon strip

The local constraints force the two rails to be translates. Their common
steps turn around a fixed axis, with orientation read from the surroundings
of each internal site. The proof uses mixed Gram determinants and no global
injectivity hypothesis. A collision is therefore an obstruction to injectivity
in any placement with the same prescribed hands.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

open scoped InnerProductSpace
open TetraStereo.Combinatorics.HexagonAlignment

variable {L : ℕ} {A X B : ℕ → V}

private theorem Rail.weighted (h : Rail L A X) (i : ℕ) (hi : i+2 ≤ L) :
    ‖(A (i+2) - A (i+1) + (A i - A (i+1))) -
      ((A (i+1) - X (i+1)) + (A (i+1) - X (i+1)))‖ ^ 2 = 8/3 := by
  apply ideal_triad
  · exact h.rung _ (by omega)
  · exact h.bond _ (by omega)
  · rw [norm_sub_rev]
    exact h.bond _ (by omega)
  · rw [sub_sub_sub_cancel_right]
    exact h.span _ hi
  · rw [sub_add_sub_cancel]
    exact h.right _ (by omega)
  · rw [sub_add_sub_cancel]
    exact h.left _ (by omega)

/-- At an internal rung the steps of both incident links on opposite
rails must agree. The step difference also recovers the middle site. -/
theorem Ideal.joint (h : Ideal L A X B) (i : ℕ) (hi : i+2 ≤ L) :
    step A (i+1) = step B (i+1) ∧ step A i = step B i ∧
    step A (i+1) - step A i =
    (A (i+1) - X (i+1)) + (B (i+1) - X (i+1)) := by
  have hab : ‖(A (i+1) - X (i+1)) - (B (i+1) - X (i+1))‖ ^ 2 = 8/3 := by
    rw [sub_sub_sub_cancel_right]
    exact h.rung _ (by omega)
  have align := (ideal_alignment hab (h.first.weighted i hi) (h.second.weighted i hi)).mp
  have hs : spans (A (i+1) - X (i+1)) (B (i+1) - X (i+1))
      (A (i+2) - A (i+1)) (B (i+2) - B (i+1))
      (A i - A (i+1)) (B i - B (i+1)) = 16/3 := by
    unfold spans
    simp only [sub_add_sub_cancel', sub_sub_sub_cancel_right]
    rw [h.rung _ hi, h.rung i (by omega)]
    norm_num
  obtain ⟨p, q, s⟩ := align hs
  unfold step
  refine ⟨p, ?_, ?_⟩
  · linear_combination (norm := module) -q
  · linear_combination (norm := module) s

theorem Ideal.parallel (h : Ideal L A X B) (hL : 2 ≤ L) (i : ℕ) (hi : i < L) :
    step A i = step B i := by
  cases i with
  | zero => exact (h.joint 0 hL).2.1
  | succ j => exact (h.joint j hi).1

theorem Ideal.offset (h : Ideal L A X B) (hL : 2 ≤ L) (i : ℕ) (hi : i ≤ L) :
    A i - B i = A 0 - B 0 := by
  induction i with
  | zero => rfl
  | succ j ih =>
    have eq := h.parallel hL j hi
    unfold step at eq
    linear_combination (norm := module) eq + ih (by omega)

theorem Ideal.middle (h : Ideal L A X B) (i : ℕ) (hi : i+2 ≤ L) :
    X (i+1) = A (i+1) - (1/2:ℝ) • (A 0 - B 0) -
    (1/2:ℝ) • (step A (i+1) - step A i) := by
  rw [← h.offset (by omega) (i+1) (by omega), (h.joint i hi).2.2]
  module

private theorem Rail.dot (h : Rail L A X) (i : ℕ) (hi : i < L) :
    ⟪step A i, A i - X i⟫_ℝ = 1/3 := by
  have hs : ‖step A i + (A i - X i)‖ ^ 2 = 8/3 := by
    rw [step, sub_add_sub_cancel]
    exact h.right _ hi
  rw [norm_add_sq_real] at hs
  have hb : ‖step A i‖ ^ 2 = 1 := h.bond _ hi
  linarith only [hb, hs, h.rung i hi.le]

theorem Ideal.perp (h : Ideal L A X B) (hL : 2 ≤ L) (i : ℕ) (hi : i < L) :
    ⟪step A i, A 0 - B 0⟫_ℝ = 0 := by
  rw [← h.offset hL i hi.le, ← sub_sub_sub_cancel_right (A i) (B i) (X i),
      inner_sub_right, h.first.dot _ hi, h.parallel hL i hi, h.second.dot _ hi, sub_self]

theorem Rail.turn (h : Rail L A X) (i : ℕ) (hi : i+2 ≤ L) :
    ⟪step A i, step A (i+1)⟫_ℝ = 1/3 := by
  have hs : ‖step A i + step A (i+1)‖ ^ 2 = 8/3 := by
    rw [add_comm, step, step, sub_add_sub_cancel]
    exact h.span i hi
  rw [norm_add_sq_real] at hs
  have hp : ‖step A i‖ ^ 2 = 1 := h.bond _ (by omega)
  have hq : ‖step A (i+1)‖ ^ 2 = 1 := h.bond _ hi
  linarith only [hs, hp, hq]

private theorem inner_explicit (u v : V) :
    ⟪u,v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 1200000 in
private theorem mixed_gram (u v s w t : V) :
    det u v t * det s w t =
    ⟪u,s⟫_ℝ * (⟪v,w⟫_ℝ * ⟪t,t⟫_ℝ - ⟪v,t⟫_ℝ * ⟪t,w⟫_ℝ) -
    ⟪u,w⟫_ℝ * (⟪v,s⟫_ℝ * ⟪t,t⟫_ℝ - ⟪v,t⟫_ℝ * ⟪t,s⟫_ℝ) +
    ⟪u,t⟫_ℝ * (⟪v,s⟫_ℝ * ⟪t,w⟫_ℝ - ⟪v,w⟫_ℝ * ⟪t,s⟫_ℝ) := by
  simp only [det, inner_explicit]
  ring

private theorem det_sq (u v t : V) (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1)
    (ht : ‖t‖^2 = 8/3) (huv : ⟪u,v⟫_ℝ = 1/3)
    (hut : ⟪u,t⟫_ℝ = 0) (hvt : ⟪v,t⟫_ℝ = 0) :
    det u v t ^ 2 = 64/27 := by
  rw [sq, mixed_gram]
  simp only [real_inner_self_eq_norm_sq, hu, hv, ht, huv, hut, hvt,
    real_inner_comm u v, zero_mul]
  ring

private theorem det_sign {x y : ℝ} (hx : x^2 = 64/27) (hy : y^2 = 64/27) :
    (decide (0 < x) = decide (0 < y) ↔ x * y = 64/27) ∧
    (decide (0 < x) ≠ decide (0 < y) ↔ x * y = -(64/27)) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with h | h
  · rw [h, ← sq, hy]
    norm_num
  · have hn : y ≠ 0 := by
      intro he
      rw [he] at hy
      norm_num at hy
    have hs : decide (0 < x) ≠ decide (0 < y) := by
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · simp [h, hneg, not_lt.mpr hneg.le]
      · simp [h, hpos, not_lt.mpr hpos.le]
    have heq : x * y = -(64/27) := by rw [h, neg_mul, ← sq, hy]
    rw [heq]
    norm_num [hs]

/-- Determinant along the full axis B→A records twice the site determinant. -/
theorem Ideal.turn_sign (h : Ideal L A X B) (i : ℕ) (hi : i+2 ≤ L) :
    hand A X i = decide (0 < det (step A i) (step A (i+1)) (A 0 - B 0)) := by
  have eq : det (A i - A (i+1)) (A (i+2) - A (i+1)) (X (i+1) - A (i+1)) =
      det (step A i) (step A (i+1)) (A 0 - B 0) / 2 := by
    rw [h.middle i hi]
    simp [det, step]
    ring
  unfold hand
  simp only [eq, div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 2)]

/-- The actual determinant at each internal site is nonzero. -/
theorem Ideal.nondegenerate (h : Ideal L A X B) (i : ℕ) (hi : i+2 ≤ L) :
    det (step A i) (step A (i+1)) (A 0 - B 0) ^ 2 = 64/27 := by
  exact det_sq _ _ _ (h.first.bond i (by omega)) (h.first.bond (i+1) hi)
    (h.rung 0 (by omega)) (h.first.turn i hi)
    (h.perp (by omega) _ (by omega)) (h.perp (by omega) _ hi)

private theorem turn_transfer (u v w t : V)
    (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1) (hw : ‖w‖^2 = 1)
    (ht : ‖t‖^2 = 8/3) (huv : ⟪u,v⟫_ℝ = 1/3) (hvw : ⟪v,w⟫_ℝ = 1/3)
    (hut : ⟪u,t⟫_ℝ = 0) (hvt : ⟪v,t⟫_ℝ = 0) (hwt : ⟪w,t⟫_ℝ = 0) :
    w = if decide (0 < det u v t) = decide (0 < det v w t) then
      (2/3:ℝ) • v - u else u := by
  have hm := mixed_gram u v v w t
  simp only [real_inner_self_eq_norm_sq, hv, ht, huv, hvw, hut, hvt,
    zero_mul] at hm
  have hc := det_sign (det_sq _ _ _ hu hv ht huv hut hvt)
    (det_sq _ _ _ hv hw ht hvw hvt hwt)
  split
  next he =>
    have hp := hc.1.mp he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [show w - ((2/3:ℝ) • v - u) = u+w - (2/3:ℝ) • v by module]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow, Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2/3), inner_smul_right, inner_add_left, real_inner_comm v w]
    linarith only [hp, hm, hu, hv, hw, huv, hvw]
  next he =>
    have hp := hc.2.mp he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_rev, norm_sub_sq_real]
    linarith only [hp, hm, hu, hw]

/-- A turn sign controls the next step given two preceding steps. -/
theorem Ideal.recurrence (h : Ideal L A X B) (i : ℕ) (hi : i+2 < L) :
    step A (i+2) = if hand A X i = hand A X (i+1)
      then (2/3:ℝ) • step A (i+1) - step A i else step A i := by
  rw [h.turn_sign i hi.le, h.turn_sign (i+1) hi]
  exact turn_transfer (step A i) (step A (i+1)) (step A (i+2)) (A 0 - B 0)
    (h.first.bond i (by omega)) (h.first.bond (i+1) hi.le) (h.first.bond (i+2) hi)
    (h.rung 0 (by omega)) (h.first.turn i hi.le) (h.first.turn (i+1) hi)
    (h.perp (by omega) _ (by omega)) (h.perp (by omega) _ hi.le)
    (h.perp (by omega) _ hi)

/-- In the 21-site witness, neither terminal choice can change X₁ = X₅. -/
theorem Ideal.five_collision (h : Ideal L A X B) (hL : 6 ≤ L)
    (h₀ : hand A X 0 = false) (h₁ : hand A X 1 = true)
    (h₂ : hand A X 2 = true) (h₃ : hand A X 3 = true) (h₄ : hand A X 4 = false) :
    X 1 = X 5 := by
  have p := h.recurrence 0 (by omega)
  have q := h.recurrence 1 (by omega)
  have r := h.recurrence 2 (by omega)
  have s := h.recurrence 3 (by omega)
  norm_num [h₀, h₁, h₂, h₃, h₄] at p q r s
  have h15 : A 5 = A 1 + step A 1 + step A 2 + step A 3 + step A 4 := by
    norm_num [step]
  rw [h.middle 0 (by omega), h.middle 4 (by omega)]
  norm_num
  rw [h15, s, r, q, p]
  module

assert_kernel_only Ideal.joint
assert_kernel_only Ideal.parallel
assert_kernel_only Ideal.offset
assert_kernel_only Ideal.middle
assert_kernel_only Ideal.perp
assert_kernel_only Rail.turn
assert_kernel_only Ideal.turn_sign
assert_kernel_only Ideal.nondegenerate
assert_kernel_only Ideal.recurrence
assert_kernel_only Ideal.five_collision

end

end TetraStereo.Combinatorics.HexagonStrip
