import TetraStereo.Combinatorics.UniversalMolResonancePhaseThreshold

/-! # The increasing side of the zero-field phase boundary

Before the turning point, the nonnegative test is confined to the
conic branch. At fixed y, a nonpositive test becomes strictly negative
as z increases on this side. The limiting y threshold is exactly x/2.
An explicit witness works throughout a punctured interval near zero.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift

/-- Reduction to the conic, including the turning point. -/
theorem rise_iff (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (hc : 0 ≤ 9*x^2-26*x*z-19*z^2) :
    0 ≤ probe x y z ↔ (x+5*z)/4 ≤ y ∧ D x y z ≤ 0 := by
  rcases lt_or_ge y ((x+5*z)/4) with lt|ge
  · refine iff_of_false (fun hq => ?_) (fun h' => lt.not_ge h'.1)
    have pos := step x z y _ hz h hy lt hq
    rw [curve_probe _ _ _ le_rfl] at pos
    have bad := (curve_sign x _ z hz h le_rfl).2.2.mp pos
    linarith only [hc,curve_vertex x z,bad]
  rw [curve_probe _ _ _ ge,and_iff_right ge]
  exact not_lt.symm.trans ((not_congr (curve_sign x y z hz h ge).1).trans not_lt)

/-- Increasing z moves every nonpositive test strictly into the triplet
region while the larger z is on the rising part of the boundary. -/
theorem rise_nonpos (x y z w : ℝ) (hz : 0 < z) (hzw : z < w) (hw : w < x)
    (hc : 0 ≤ 9*x^2-26*x*w-19*w^2) (hy : 0 ≤ y) (hq : probe x y z ≤ 0) :
    probe x y w < 0 := by
  by_contra! opp
  obtain ⟨hvy,hd⟩ := (rise_iff x y w (hz.trans hzw) hw hy hc).mp opp
  have hvz : (x+5*z)/4 ≤ y := by linarith only [hvy,hzw]
  have hp := mul_pos (sub_pos.mpr hzw) (show 0 < 12*y-2*x-z-w by linarith)
  have hd' : D x y z < 0 := by
    unfold D at hd ⊢
    linarith only [hd,hp]
  rw [curve_probe _ _ _ hvz] at hq
  exact hq.not_gt ((curve_sign x y z hz (hzw.trans hw) hvz).2.2.mpr hd')

theorem rise (x y z w : ℝ) (hz : 0 < z) (hzw : z < w) (hw : w < x)
    (hc : 0 ≤ 9*x^2-26*x*w-19*w^2) (hy : 0 ≤ y) (hq : probe x y z = 0) :
    probe x y w < 0 :=
  rise_nonpos x y z w hz hzw hw hc hy hq.le

theorem rise_half (x z : ℝ) (hz : 0 < z) (h : z < x)
    (hc : 0 ≤ 9*x^2-26*x*z-19*z^2) : probe x (x/2) z < 0 := by
  by_contra! opp
  have hd := ((rise_iff x (x/2) z hz h (by linarith) hc).mp opp).2
  have hp := mul_pos hz (show 0 < 4*x-z by linarith)
  unfold D at hd
  linarith only [hd,hp]

/-- A quantitative interval where any fixed base above x/2 gives a
strict singlet ground state. The right endpoint is included. -/
theorem rise_near_zero (x y z : ℝ) (hx : 0 < x) (hy : x/2 < y)
    (hz : 0 < z) (hle : z ≤ min (x/10) (y-x/2)) :
    z < x ∧ 0 < 9*x^2-26*x*z-19*z^2 ∧ 0 < probe x y z := by
  obtain ⟨hxz,hyz⟩ := le_min_iff.mp hle
  have h : z < x := by linarith only [hx,hxz]
  have hv : (x+5*z)/4 ≤ y := by linarith only [hx,hxz,hy]
  refine ⟨h,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hxz hx.le,
      mul_le_mul_of_nonneg_right hxz hz.le,sq_pos_of_pos hx]
  rw [curve_probe _ _ _ hv]
  apply (curve_sign x y z hz h hv).2.2.mpr
  have p := mul_le_mul_of_nonneg_left hyz (show 0 ≤ y by linarith)
  have q := mul_pos hx (sub_pos.mpr hy)
  unfold D
  linarith only [p,q,mul_pos hx hz,sq_nonneg z]

theorem rise_exists (x y : ℝ) (hx : 0 < x) (hy : x/2 < y) :
    ∃ z, 0 < z ∧ z < x ∧ 0 ≤ 9*x^2-26*x*z-19*z^2 ∧ 0 < probe x y z := by
  have hz : 0 < min (x/10) (y-x/2) := lt_min (by linarith) (sub_pos.mpr hy)
  obtain ⟨h,hc,hq⟩ := rise_near_zero x y _ hx hy hz le_rfl
  exact ⟨_,hz,h,hc.le,hq⟩

assert_kernel_only rise_iff
assert_kernel_only rise_nonpos
assert_kernel_only rise
assert_kernel_only rise_half
assert_kernel_only rise_near_zero
assert_kernel_only rise_exists

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
