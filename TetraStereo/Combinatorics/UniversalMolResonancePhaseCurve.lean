import TetraStereo.Combinatorics.UniversalMolResonancePhaseShiftAux

/-! # The common-root curve of the singlet and triplet blocks

Away from `z*(x-z) = 0`, two determinant roots coincide precisely on
the conic `D = 0`, at the single possible shift `ell`. If `x > z > 0`
and `ell ≥ 0`, the sign of the triplet determinant there is the reverse
of the sign of `D`. As `y` increases in this range the determinant can
pass through zero only in the direction from negative to positive.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

def D (x y z : ℝ) := 3*x^2-2*x*z-12*y^2+12*y*z-z^2

theorem curve_vertex (x z : ℝ) : 4 * D x ((x+5*z)/4) z = 9*x^2 - 26*x*z - 19*z^2 := by
  unfold D
  ring

theorem curve_identity (x y z : ℝ) : R x y z (ell x y z) = -(D x y z)/4 := by
  unfold D R r ell
  ring

theorem common_root (x y z s : ℝ) (hd : d x z ≠ 0) :
    P x y z s = 0 ∧ Q x y z s = 0 ↔ s = ell x y z ∧ D x y z = 0 := by
  constructor
  · rintro ⟨hp,hq⟩
    have hr : R x y z s = 0 := by
      unfold Q at hq
      rw [hp,mul_zero,zero_sub,neg_eq_zero] at hq
      exact (mul_eq_zero.mp hq).resolve_left hd
    unfold P at hp
    rw [hr,mul_zero,zero_add] at hp
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero two_ne_zero hd))
    rw [← eq,curve_identity] at hr
    exact ⟨eq.symm,by linarith only [hr]⟩
  · rintro ⟨rfl,hd0⟩
    simp [Q,P,curve_identity,hd0]

private theorem curve_factor (x y z : ℝ) :
    Q x y z (ell x y z) =
      ((ell x y z+b x y z)*(ell x y z+a x y z)-d x z) * (-D x y z/4) := by
  rw [Q,P,curve_identity]
  ring

private theorem curve_pos (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : (x+5*z)/4 ≤ y) :
    0 < (ell x y z+b x y z)*(ell x y z+a x y z)-d x z := by
  have hb : z < ell x y z+b x y z := by unfold ell b; linarith
  have ha : x-z < ell x y z+a x y z := by unfold ell a; linarith
  apply sub_pos.mpr
  exact (mul_lt_mul_of_pos_right hb (sub_pos.mpr h)).trans
    (mul_lt_mul_of_pos_left ha (hz.trans hb))

theorem curve_sign (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : (x+5*z)/4 ≤ y) :
    (Q x y z (ell x y z) < 0 ↔ 0 < D x y z) ∧
    (Q x y z (ell x y z) = 0 ↔ D x y z = 0) ∧
    (0 < Q x y z (ell x y z) ↔ D x y z < 0) := by
  have hf := curve_pos x y z hz h hy
  rw [curve_factor]
  have neg (t : ℝ) : ((ell x y z+b x y z)*(ell x y z+a x y z)-d x z) * t < 0 ↔ t < 0 := by
    simpa only [mul_zero] using
      (mul_lt_mul_iff_right₀ hf (b := t) (c := 0))
  simp only [neg,mul_eq_zero,hf.ne',false_or,mul_pos_iff_of_pos_left hf]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro p <;> linarith only [p]

theorem curve_step (x z y w : ℝ) (hz : 0 < z) (h : z < x) (hy : (x+5*z)/4 ≤ y)
    (hyw : y < w) (hq : 0 ≤ Q x y z (ell x y z)) : 0 < Q x w z (ell x w z) := by
  have hd : D x y z ≤ 0 := not_lt.mp (fun hp => hq.not_gt ((curve_sign x y z hz h hy).1.mpr hp))
  apply (curve_sign x w z hz h (hy.trans hyw.le)).2.2.mpr
  have hp := mul_pos (sub_pos.mpr hyw) (show 0 < w+y-z by linarith only [hz,h,hy,hyw])
  unfold D at hd ⊢
  linarith only [hd,hp]

theorem curve_zero (x z : ℝ) (hz : 0 < z) (h : z < x) :
    Q x 0 z (max 0 (ell x 0 z)) < 0 := by
  rw [max_eq_left (show ell x 0 z ≤ 0 by unfold ell; linarith)]
  have ident : Q x 0 z 0 = -((x-z)*(2*x+z)*((x-z)*(x+z)+2*x*z))/2 := by
    unfold Q P R r ell a b d
    ring
  rw [ident]
  have hx := hz.trans h
  have hsub := sub_pos.mpr h
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)

theorem curve_x (x z : ℝ) (hz : 0 < z) (h : z < x) :
    0 < Q x x z (max 0 (ell x x z)) := by
  rcases le_total ((x+5*z)/4) x with ge|le
  · rw [max_eq_right (show 0 ≤ ell x x z by unfold ell; linarith)]
    apply (curve_sign x x z hz h ge).2.2.mpr
    have hp := mul_pos (show 0 < 9*x-z by linarith) (sub_pos.mpr h)
    unfold D
    linarith only [hp]
  · rw [max_eq_left (show ell x x z ≤ 0 by unfold ell; linarith)]
    have ident : Q x x z 0 = z^2*(4*x-z)*(5*x+z)/2 := by
      unfold Q P R r ell a b d
      ring
    rw [ident]
    have hx := hz.trans h
    have hp : 0 < 4*x-z := by linarith
    positivity

assert_kernel_only curve_vertex
assert_kernel_only curve_identity
assert_kernel_only common_root
assert_kernel_only curve_sign
assert_kernel_only curve_step
assert_kernel_only curve_zero
assert_kernel_only curve_x
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
