import TetraStereo.Combinatorics.UniversalPlaneHubRange

/-!
# Necessary conditions for a three-tip hub in an arbitrary band

The projected signs give three cases. Equal signs impose a minimum
spread. Alternating signs have a fixed minimum enclosing radius. In
the remaining cases the squared radius trades against the allowed
spread, with a quadratic correction up to width one.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Hub
open HexagonStrip

noncomputable def adjacentCut (l h : ℝ) : ℝ :=
  2 + max (1 - (h-l)) 0 ^ 2 / 2

def Permits (l h : ℝ) (a b c : Bool) : Prop :=
  if a = c then
    if a = b then 1 ≤ h-l ∧ 1 < h else 25/16 ≤ h
  else adjacentCut l h ≤ h

noncomputable def witness (t l h : ℝ) (a b c : Bool) : V :=
  if a = c then
    if a = b then !₂[t, Real.sqrt (h-1), if b then 1 else -1]
    else !₂[t, Real.sqrt (h-25/16), if a then 1/4 else -1/4]
  else
    let u := max (1-(h-l)) 0
    !₂[t + (if a = b then -u/2 else u/2), Real.sqrt (h-adjacentCut l h),
      if b then -u/2 else u/2]

variable {t l h : ℝ} {a b c : Bool} {q : V}

private theorem uniform_bound (ok : Band t l h a a a q) (ne : q ≠ tip t a) :
    1 ≤ h-l ∧ 1 < h := by
  have id : ‖q - tip (t-1) a‖^2 + ‖q - tip (t+1) a‖^2 =
      2 * ‖q - tip t a‖^2 + 2 := by
    simp only [tip_dist]
    ring
  have pos : 0 < ‖q - tip t a‖^2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  constructor <;> linarith only [id, pos, ok.1.2, ok.2.1.1, ok.2.2.2]

private theorem alternating_bound (ok : Band t l h a b a q) (ab : a ≠ b) :
    25/16 ≤ h := by
  let z : ℝ := if a then 1/4 else -1/4
  have id : 5 * ‖q - tip (t-1) a‖^2 + 6 * ‖q - tip t b‖^2 +
      5 * ‖q - tip (t+1) a‖^2 =
      25 + 16 * ((q 0 - t)^2 + (q 1)^2 + (q 2 - z)^2) := by
    unfold z
    cases a <;> cases b <;> simp at ab <;> simp [tip_dist] <;> ring
  linarith only [id, ok.1.2, ok.2.1.2, ok.2.2.2, sq_nonneg (q 0-t), sq_nonneg (q 1),
    sq_nonneg (q 2-z)]

private theorem distance_lower {u x : ℝ} (p : 0 ≤ u)
    (r : u ≤ 2*x ∨ u ≤ -(2*x)) : u^2 ≤ 4*x^2 := by
  rcases r with g | g
  · linarith only [(sq_le_sq₀ p (p.trans g)).mpr g]
  linarith only [(sq_le_sq₀ p (p.trans g)).mpr g]

private theorem adjacent_bound (ok : Band t l h a b c q) (ac : a ≠ c) :
    adjacentCut l h ≤ h := by
  have id : ‖q - tip (t-1) a‖^2 + ‖q - tip (t+1) c‖^2 =
      4 + 2 * ((q 0-t)^2 + (q 1)^2 + (q 2)^2) := by
    cases a <;> cases c <;> simp at ac <;> simp [tip_dist] <;> ring
  have avg := id.symm.le.trans (add_le_add ok.1.2 ok.2.2.2)
  unfold adjacentCut
  rcases le_total (1 - (h-l)) 0 with wide | thin
  · rw [max_eq_right wide]
    linarith only [avg, sq_nonneg (q 0-t), sq_nonneg (q 1), sq_nonneg (q 2)]
  rw [max_eq_left thin]
  have axes : (1-(h-l) ≤ 2*(q 0-t) ∨ 1-(h-l) ≤ -(2*(q 0-t))) ∧
      (1-(h-l) ≤ 2*(q 2) ∨ 1-(h-l) ≤ -(2*(q 2))) := by
    have left := ok.1.2
    have mid := ok.2.1.1
    have right := ok.2.2.2
    cases a <;> cases b <;> cases c <;> simp at ac <;>
      simp [tip_dist] at left mid right <;> constructor <;>
      first | (left; linarith only [left, mid, right]) | (right; linarith only [left, mid, right])
  linarith only [avg, distance_lower thin axes.1, distance_lower thin axes.2, sq_nonneg (q 1)]

theorem permits_of_band (ok : Band t l h a b c q) (ne : q ≠ tip t b) :
    Permits l h a b c := by
  unfold Permits
  split
  · next ac =>
    subst c
    split
    · next ab => subst b; exact uniform_bound ok ne
    next ab => exact alternating_bound ok ab
  next ac => exact adjacent_bound ok ac

assert_kernel_only permits_of_band

end TetraStereo.Combinatorics.UniversalStereo.Plane.Hub
