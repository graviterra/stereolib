import TetraStereo.Combinatorics.UniversalPlaneData

/-!
# A distance realization of a not-all-equal clause

The three sites lie over equally spaced positions on a line, each at
signed height one. When all signs agree, no point is equidistant from
the three sites. For each other assignment an explicit rational offset
gives a common squared distance of 41/16. The second coordinate is
strictly positive, so this point is distinct from every site on the
same two lines.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Hub
open HexagonStrip

noncomputable def tip (t : ℝ) (s : Bool) : V := !₂[t, 0, if s then 1 else -1]

def Fits (t : ℝ) (a b c : Bool) (q : V) :=
  ‖q - tip (t-1) a‖^2 = 41/16 ∧ ‖q - tip t b‖^2 = 41/16 ∧
    ‖q - tip (t+1) c‖^2 = 41/16

theorem tip_dist (q : V) (t : ℝ) (s : Bool) :
    ‖q - tip t s‖^2 = (q 0 - t)^2 + (q 1)^2 +
      (q 2 - if s then 1 else -1)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  conv_rhs => arg 1; arg 2; rw [← sub_zero (q 1)]
  rfl

theorem forces_any {t d : ℝ} {a b c : Bool} {q : V}
    (ha : ‖q - tip (t-1) a‖^2 = d) (hb : ‖q - tip t b‖^2 = d)
    (hc : ‖q - tip (t+1) c‖^2 = d) : ¬ (a = b ∧ b = c) := by
  rintro ⟨rfl, rfl⟩
  simp only [tip_dist] at ha hb hc
  linarith

theorem forces {t : ℝ} {a b c : Bool} {q : V} (h : Fits t a b c q) :
    ¬ (a = b ∧ b = c) :=
  forces_any h.1 h.2.1 h.2.2

/-- Rational offsets relative to the middle position, before translation. -/
def offset (a b c : Bool) : ℚ × ℚ × ℚ :=
  if a = c then (0, 1, if a then 1/4 else -1/4)
  else (if a = b then -1/2 else 1/2, 1/4, if b then -1/2 else 1/2)

noncomputable def point (t : ℝ) (a b c : Bool) : V :=
  let d := offset a b c
  !₂[t + d.1, d.2.1, d.2.2]

theorem point_coords (t : ℝ) (a b c : Bool) :
    point t a b c 0 = t + (offset a b c).1 ∧
    point t a b c 1 = (offset a b c).2.1 ∧
    point t a b c 2 = (offset a b c).2.2 :=
  ⟨rfl, rfl, rfl⟩

theorem fits (t : ℝ) (a b c : Bool) (h : ¬ (a = b ∧ b = c)) :
    Fits t a b c (point t a b c) := by
  obtain ⟨x, y, z⟩ := point_coords t a b c
  simp only [Fits, tip_dist, x, y, z]
  cases a <;> cases b <;> cases c <;> simp at h <;> norm_num [offset]

theorem near (t : ℝ) (a b c : Bool) :
    t - 1 ≤ point t a b c 0 ∧ point t a b c 0 ≤ t + 1 := by
  rw [(point_coords t a b c).1]
  cases a <;> cases b <;> cases c <;> norm_num [offset] <;> linarith

theorem above (t : ℝ) (a b c : Bool) : 0 < point t a b c 1 := by
  rw [(point_coords t a b c).2.1]
  cases a <;> cases b <;> cases c <;> norm_num [offset]

assert_kernel_only forces_any
assert_kernel_only forces
assert_kernel_only fits
assert_kernel_only near
assert_kernel_only above

end TetraStereo.Combinatorics.UniversalStereo.Plane.Hub
