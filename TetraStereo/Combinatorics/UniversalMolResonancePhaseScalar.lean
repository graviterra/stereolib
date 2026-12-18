import TetraStereo.Combinatorics.UniversalMolResonancePhaseShiftAux

/-!
# A single sign change before the scalar singlet boundary

Write V = (x + 5 z)/4. For 0 ≤ y < V the sign test compares
r(y) with 4 d (V − y) b(y) / (a(y) b(y) − d). If r wins at y,
its chord to V beats the same threshold strictly at every later
point. The proof keeps all positive denominators cleared.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift

private noncomputable def fac (x y z : ℝ) := a x y z * b x y z - d x z

private theorem form (x y z : ℝ) :
    Q x y z 0 = fac x y z * r x y z - 4*d x z*b x y z*((x+5*z)/4-y) := by
  unfold Q P R fac ell
  ring

private theorem endpoint (x z y : ℝ) (hz : 0 < z) (h : z < x)
    (hle : y ≤ (x+5*z)/4) (hr : 0 < r x y z) :
    0 < r x ((x+5*z)/4) z := by
  rcases le_total x (3*z) with small | large
  · have prod := mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 9*x+z by linarith)
    unfold r
    nlinarith only [prod,sq_pos_of_pos hz]
  · have prod := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 2*x-y-(x+5*z)/4-z by linarith)
    unfold r at hr ⊢
    nlinarith only [prod,hr]

private theorem chord (x z y w : ℝ) (hz : 0 < z) (h : z < x)
    (hyw : y < w) (hw : w ≤ (x+5*z)/4) (hr : 0 < r x y z) :
    ((x+5*z)/4-w) * r x y z < ((x+5*z)/4-y) * r x w z := by
  have pos := endpoint x z y hz h (hyw.le.trans hw) hr
  have lower := mul_pos (sub_pos.mpr hyw) (add_pos_of_pos_of_nonneg pos
    (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (hyw.le.trans hw))))
  unfold r at lower ⊢
  linarith only [lower]

theorem scalar_step (x z y w : ℝ) (hz : 0 < z) (h : z < x)
    (hy : 0 ≤ y) (hyw : y < w) (hw : w ≤ (x+5*z)/4)
    (hq : 0 ≤ Q x y z 0) : 0 < Q x w z 0 := by
  have byp : 0 < b x y z := by unfold b; linarith
  have bwp : 0 < b x w z := by unfold b; linarith
  have dp : 0 < d x z := mul_pos hz (sub_pos.mpr h)
  have fp : 0 < fac x y z := by
    have excess := mul_pos (sub_pos.mpr h) (show 0 < 2*b x y z-z by unfold b; linarith)
    unfold fac a d
    linarith only [excess,mul_nonneg hy byp.le]
  have vy := sub_pos.mpr (hyw.trans_le hw)
  have vw := sub_nonneg.mpr hw
  rw [form,sub_nonneg] at hq
  have ry : 0 < r x y z := pos_of_mul_pos_right (lt_of_lt_of_le
    (mul_pos (mul_pos (mul_pos (by norm_num) dp) byp) vy) hq) fp.le
  have cross := chord x z y w hz h hyw hw ry
  have rwpos : 0 < r x w z := pos_of_mul_pos_right
    ((mul_nonneg vw ry.le).trans_lt cross) vy.le
  have bound : 4*d x z*b x y z*((x+5*z)/4-w) < fac x y z*r x w z := by
    apply lt_of_mul_lt_mul_left _ vy.le
    linarith only [mul_lt_mul_of_pos_left cross fp,mul_le_mul_of_nonneg_left hq vw]
  have ratio : fac x y z * b x w z < fac x w z * b x y z := by
    have pos := mul_pos (sub_pos.mpr hyw) (add_pos (mul_pos byp bwp) dp)
    unfold fac a b at *
    linarith only [pos]
  rw [form,sub_pos]
  apply lt_of_mul_lt_mul_left _ byp.le
  linarith only [mul_lt_mul_of_pos_left bound bwp,mul_lt_mul_of_pos_right ratio rwpos]

assert_kernel_only scalar_step

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
