import TetraStereo.Combinatorics.UniversalMolResonancePhaseZero

/-!
# Return of the cubic singlet beyond equal intertriangle and leg exchange

For 0 < y < x and z > x there is one crossing of the scalar and cubic
singlets. The total ground spin stays zero on both sides and at the
crossing. A weighted difference determines the sign of P(0) without
differentiating its roots.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift

theorem return_polynomial (x y z : ℝ) :
    P x y z 0 = -3*z^3 + (4*x+2*y)*z^2 + (x-y)^2*(z-2*x-y) := by
  unfold P R d a ell r
  ring

private theorem return_start (x y : ℝ) (hy : 0 < y) (h : y < x) :
    0 < P x y x 0 := by
  rw [return_polynomial]
  have e : 0 < y*(3*x^2+y*(x-y)) := by
    have d := sub_pos.mpr h
    positivity
  linarith only [e]

private theorem return_step (x y z w : ℝ) (hy : 0 < y) (h : y < x)
    (hz : x ≤ z) (hw : z < w) (p : 0 ≤ P x y w 0) : 0 < P x y z 0 := by
  have e : (w-x)*P x y z 0 = (z-x)*P x y w 0 +
      (w-z)*(P x y x 0 + (z-x)*(w-x)*(5*x-2*y+3*(z-x+w-x))) := by
    simp only [return_polynomial]
    ring
  have s := return_start x y hy h
  have a := sub_nonneg.mpr hz
  have b := sub_pos.mpr hw
  have c := sub_pos.mpr (hz.trans_lt hw)
  have q : 0 < 5*x-2*y+3*(z-x+w-x) := by linarith
  apply pos_of_mul_pos_right _ c.le
  rw [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg a p)
    (mul_pos b (add_pos_of_pos_of_nonneg s (mul_nonneg (mul_nonneg a c.le) q.le)))

private theorem return_end (x y : ℝ) (hy : 0 < y) (h : y < x) :
    P x y (2*x+y) 0 < 0 := by
  rw [return_polynomial]
  have hx := hy.trans h
  have k : 0 < (2*x+y)^3 := by positivity
  linarith only [k]

theorem return_root (x y : ℝ) (hy : 0 < y) (h : y < x) :
    ∃! c, x < c ∧ P x y c 0 = 0 := by
  have l := return_start x y hy h
  have r := return_end x y hy h
  have cont : Continuous (fun z => P x y z 0) := by
    simp only [return_polynomial]
    fun_prop
  obtain ⟨c,hc,eq⟩ := intermediate_value_Icc' (show x ≤ 2*x+y by linarith) cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (P x y (2*x+y) 0) (P x y x 0) from ⟨r.le,l.le⟩)
  have xc := lt_of_le_of_ne hc.1 (fun e => l.ne' (e ▸ eq))
  refine ⟨c,⟨xc,eq⟩,?_⟩
  rintro w ⟨xw,p⟩
  rcases lt_trichotomy w c with lt|e|gt
  · exact (p.le.not_gt (return_step x y w c hy h xw.le lt eq.ge)).elim
  · exact e
  exact (eq.le.not_gt (return_step x y c w hy h xc.le gt p.ge)).elim

private theorem positive_above (x y z s : ℝ) (hy : 0 < y) (h : y < x)
    (hz : x ≤ z) (hu : z ≤ 2*x+y) (hs : 0 < s) (p : 0 ≤ P x y z 0) :
    0 < P x y z s := by
  have hx := hy.trans h
  have hzp := hx.trans_le hz
  have coeff : 0 < z*(6*x+3*y-2*z) - (x-y)^2 := by
    have bound : 2*x+y ≤ 6*x+3*y-2*z := by linarith only [hu]
    have l := mul_le_mul_of_nonneg_left bound hzp.le
    have k := mul_le_mul_of_nonneg_right hz (show 0 ≤ 2*x+y by positivity)
    linarith only [l,k,sq_pos_of_pos hx,mul_pos hy (sub_pos.mpr h),mul_pos hx hy]
  have e : P x y z s = P x y z 0 + s * ((z*(6*x+3*y-2*z) - (x-y)^2) +
      s*(2*x+y+2*z+s)) := by
    unfold P R a r d ell
    ring
  rw [e]
  exact add_pos_of_nonneg_of_pos p (mul_pos hs (add_pos coeff (by positivity)))

private theorem return_orders (x y z c : ℝ) (hy : 0 < y) (h : y < x)
    (hz : x ≤ z) (hc : x < c) (p : P x y c 0 = 0) :
    (0 < P x y z 0 ↔ z < c) ∧ (P x y z 0 = 0 ↔ z = c) ∧ (P x y z 0 < 0 ↔ c < z) := by
  rcases lt_trichotomy z c with lt|e|gt
  · have a := return_step x y z c hy h hz lt p.ge
    exact ⟨iff_of_true a lt,iff_of_false a.ne' lt.ne,iff_of_false a.not_gt lt.not_gt⟩
  · subst z
    simp [p]
  have a : P x y z 0 < 0 := lt_of_not_ge fun q =>
    p.le.not_gt (return_step x y c z hy h hc.le gt q)
  exact ⟨iff_of_false a.not_gt gt.not_gt,iff_of_false a.ne gt.ne',iff_of_true a gt⟩

private theorem return_lower (x y z : ℝ) (hy : 0 < y) (h : y < x) (hz : x ≤ z)
    (hu : z ≤ 2*x+y) (p : 0 ≤ P x y z 0) : low x y z 0 = A x y z := by
  have hx := hy.trans h
  have l := (le_low_zero x y z 0 hx.le hy.le (hx.trans_le hz) le_rfl).mpr
    (fun s hs => (positive_above x y z s hy h hz hu hs p).ne')
  rw [sub_zero] at l
  exact le_antisymm (low_zero_le_A x y z) l

private theorem return_upper (x y z : ℝ) (hz : 0 < z) (p : P x y z 0 < 0) :
    low x y z 0 < A x y z := by
  obtain ⟨s,hs,root⟩ := P_after x y z 0 hz le_rfl p
  linarith only [hs,low_zero_le x y z s root]

private theorem cubic_mode (x y z : ℝ) :
    Mode (matrices x y z 2) (low x y z 0) ↔ P x y z (A x y z - low x y z 0) = 0 := by
  let s := A x y z - low x y z 0
  have e : low x y z 0 = A x y z - s := (sub_sub_cancel _ _).symm
  change Mode (n := 3) _ _ ↔ P x y z s = 0
  rw [e,mode_iff_det]
  change shiftedDet (n := 3) (matrices x y z 2) (A x y z - s) = 0 ↔ _
  rw [det_P]

/-- At the unique exchange c the two distinct singlet blocks tie.
For z > c the cubic block lies strictly below the scalar level A.
In the entire sweep z > x no triplet, quintet or septet ever wins. -/
theorem singlet_return (x y : ℝ) (hy : 0 < y) (h : y < x) :
    ∃ c, x < c ∧ c < 2*x+y ∧ P x y c 0 = 0 ∧
      ∀ z, x < z →
        (low x y z 0 = A x y z ↔ z ≤ c) ∧
        (low x y z 0 < A x y z ↔ c < z) ∧
        (Mode (matrices x y z 2) (low x y z 0) ↔ c ≤ z) ∧
        low x y z 0 < low x y z 1 ∧
        GroundSpin x y z 0 0 ∧ ¬ GroundSpin x y z 0 1 ∧
        ¬ GroundSpin x y z 0 2 ∧ ¬ GroundSpin x y z 0 3 := by
  obtain ⟨c,⟨hc,p⟩,_⟩ := return_root x y hy h
  have hu := (return_orders x y (2*x+y) c hy h (by linarith) hc p).2.2.mp (return_end x y hy h)
  refine ⟨c,hc,hu,p,?_⟩
  intro z hz
  have hx := hy.trans h
  have zp := hx.trans hz
  obtain ⟨_,b,d⟩ := return_orders x y z c hy h hz.le hc p
  obtain ⟨zero,one,high⟩ := zero_field x y z hx.le hy.le zp
  rw [test,if_pos hz] at zero one
  refine ⟨?_,?_,?_,left_gap x y z hx.le hy.le zp hz,zero.mpr zero_le_one,
    mt one.mp (not_le.mpr zero_lt_one),high⟩
  · constructor
    · intro e
      exact le_of_not_gt fun lt => (return_upper x y z zp (d.mpr lt)).ne e
    intro le
    exact return_lower x y z hy h hz.le (le.trans hu.le)
      (le_of_not_gt fun neg => le.not_gt (d.mp neg))
  · constructor
    · intro lt
      by_contra! le
      exact lt.ne (return_lower x y z hy h hz.le (le.trans hu.le)
        (le_of_not_gt fun neg => le.not_gt (d.mp neg)))
    exact fun lt => return_upper x y z zp (d.mpr lt)
  rw [cubic_mode]
  rcases le_or_gt z c with le|gt
  · have e := return_lower x y z hy h hz.le (le.trans hu.le)
      (le_of_not_gt fun neg => le.not_gt (d.mp neg))
    rw [e,sub_self,b]
    exact ⟨fun eq => eq.ge,fun ge => le_antisymm le ge⟩
  have lt := return_upper x y z zp (d.mpr gt)
  exact iff_of_true ((low_zero_root x y z hx.le hy.le zp).resolve_left
    (sub_pos.mpr lt).ne') gt.le

assert_kernel_only singlet_return
assert_kernel_only return_polynomial
assert_kernel_only return_root
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
