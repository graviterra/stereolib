import TetraStereo.Combinatorics.UniversalMolResonancePhaseShiftAux
import Mathlib.Topology.Order.IntermediateValue

/-!
# Singlet and triplet comparison for the half-cone x ≤ z

The coordinate s increases as energy decreases. When x < z, each
nonnegative quartic root leads to a point at least as far to the right
where the cubic is negative. On x = z the two polynomials have exactly
the same nonnegative roots, with a direct test for their existence.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift

private theorem small_base (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 < z) (h : x < z) (he : ell x y z ≤ 0) : 0 < r x y z := by
  unfold ell at he
  have bound : 2*y ≤ 3*z := by linarith
  have prod := mul_nonneg (show 0 ≤ 3*z+2*(x-y) by linarith)
    (show 0 ≤ 3*z-2*(x-y) by linarith)
  unfold r
  nlinarith only [prod,mul_le_mul_of_nonneg_right bound hz.le,sq_pos_of_pos hz]

private theorem auxiliary_root (x y z s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 < z) (h : x < z) (hs : 0 ≤ s) (hr : R x y z s ≤ 0) :
    ∃ u, s ≤ u ∧ u < ell x y z ∧ R x y z u = 0 := by
  have he : 0 < ell x y z := by
    by_contra! hn
    have pos := small_base x y z hx hy hz h hn
    unfold R at hr
    nlinarith only [hr,pos,sq_nonneg s,mul_nonneg hz.le hs]
  have yz : z < y := by unfold ell at he; linarith
  have endpos : 0 < R x y z (ell x y z) := by
    unfold R r ell
    nlinarith only [mul_pos (show 0 < 3*x+z by linarith) (sub_pos.mpr h),
      mul_pos (hz.trans yz) (sub_pos.mpr yz)]
  have le : s ≤ ell x y z := by
    by_contra! hn
    unfold R at hr endpos
    nlinarith only [hr,endpos,mul_pos hz (sub_pos.mpr hn),
      mul_pos (add_pos he (he.trans hn)) (sub_pos.mpr hn)]
  have cont : Continuous (R x y z) := by unfold R; fun_prop
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc le cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (R x y z s) (R x y z (ell x y z)) from ⟨hr,endpos.le⟩)
  exact ⟨u,hu.1,lt_of_le_of_ne hu.2 (fun e => endpos.ne' (e ▸ eq)),eq⟩

/-- Every quartic root at or below the scalar singlet energy leads to
a strictly negative cubic value at the same or a lower energy. -/
theorem left (x y z s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (h : x < z) (hs : 0 ≤ s) (hq : Q x y z s = 0) :
    ∃ u, s ≤ u ∧ P x y z u < 0 := by
  have hd : d x z < 0 := by unfold d; exact mul_neg_of_pos_of_neg hz (sub_neg.mpr h)
  rcases lt_or_ge 0 (R x y z s) with pos | neg
  · refine ⟨s,le_rfl,?_⟩
    have sb : 0 < s + b x y z := by unfold b; linarith
    by_contra! bad
    unfold Q at hq
    linarith only [hq,mul_neg_of_neg_of_pos hd pos,mul_nonneg sb.le bad]
  obtain ⟨u,le,lt,eq⟩ := auxiliary_root x y z s hx hy hz h hs neg
  refine ⟨u,le,?_⟩
  unfold P
  rw [eq,mul_zero,zero_add]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hd) (sub_pos.mpr lt)

theorem diagonal (x y z s : ℝ) (hy : 0 ≤ y) (hz : 0 < z)
    (h : x = z) (hs : 0 ≤ s) : Q x y z s = 0 ↔ P x y z s = 0 := by
  have sb : 0 < s + b x y z := by unfold b; linarith
  have hd : d x z = 0 := by simp [d,h]
  simp only [Q,hd,zero_mul,sub_zero,mul_eq_zero,sb.ne',false_or]

theorem diagonal_exists (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 < z)
    (h : x = z) : (∃ s, 0 ≤ s ∧ P x y z s = 0) ↔ y * r x y z ≤ 0 := by
  have factor (s : ℝ) : P x y z s = (s+y)*R x y z s := by
    unfold P d a
    rw [h]
    ring
  constructor
  · rintro ⟨s,hs,eq⟩
    by_contra! bad
    have hr : 0 < r x y z := pos_of_mul_pos_right bad hy
    have yp : 0 < y := pos_of_mul_pos_left bad hr.le
    have pos : 0 < R x y z s := by unfold R; positivity
    rw [factor] at eq
    exact (mul_pos (add_pos_of_nonneg_of_pos hs yp) pos).ne' eq
  · intro bound
    rcases hy.eq_or_lt with e | yp
    · exact ⟨0,le_rfl,by rw [factor,← e,zero_add,zero_mul]⟩
    have hr : r x y z ≤ 0 := nonpos_of_mul_nonpos_right bound yp
    let w := 1 - r x y z
    have hw : 0 ≤ w := by unfold w; linarith
    have rw0 : R x y z 0 ≤ 0 := by simpa [R] using hr
    have rww : 0 ≤ R x y z w := by
      have hn := mul_nonneg hz.le hw
      unfold R w
      unfold w at hn
      nlinarith only [hr,sq_nonneg (r x y z),hn]
    have cont : Continuous (R x y z) := by unfold R; fun_prop
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hw cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (R x y z 0) (R x y z w) from ⟨rw0,rww⟩)
    exact ⟨s,hs.1,by rw [factor,eq,mul_zero]⟩

assert_kernel_only left
assert_kernel_only diagonal
assert_kernel_only diagonal_exists

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
