import TetraStereo.Combinatorics.UniversalMolResonancePhaseShiftAux
import Mathlib.Topology.Order.IntermediateValue

/-!
# A negative shifted determinant forces a later root

One explicit upper endpoint makes both the cubic and the quartic
positive. This avoids any assumption on the ordering of the other roots.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift

noncomputable section

private theorem right_endpoint (x y z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    ∃ u, s < u ∧ 0 < P x y z u ∧ 0 < Q x y z u := by
  let u := s + 6 + |r x y z| + |ell x y z| + |d x z| + |a x y z| + |b x y z|
  have hr := abs_nonneg (r x y z)
  have he := abs_nonneg (ell x y z)
  have hd := abs_nonneg (d x z)
  have ha := abs_nonneg (a x y z)
  have hb := abs_nonneg (b x y z)
  have su : s < u := by unfold u; linarith
  have u5 : 5 < u := by unfold u; linarith
  have hu : 0 < u := hs.trans_lt su
  have ur : -u ≤ r x y z := by unfold u; linarith [neg_le_abs (r x y z)]
  have ue : |ell x y z| ≤ u := by unfold u; linarith
  have ua : 1 + |d x z| ≤ u + a x y z := by unfold u; linarith [neg_le_abs (a x y z)]
  have ub : 1 + |d x z| ≤ u + b x y z := by unfold u; linarith [neg_le_abs (b x y z)]
  have hR : 4*u < R x y z u := by
    unfold R
    nlinarith only [ur,mul_pos hz hu,mul_pos (sub_pos.mpr u5) hu]
  have Rpos : 0 < R x y z u := by linarith only [hR,hu]
  have err : -(4 * |d x z| * u) ≤ 2*d x z*(ell x y z-u) := by
    have t : |ell x y z-u| ≤ 2*u := by
      have h := abs_sub (ell x y z) u
      rw [abs_of_pos hu] at h
      linarith only [h,ue]
    have g := neg_abs_le (d x z * (ell x y z-u))
    rw [abs_mul] at g
    linarith only [g,mul_le_mul_of_nonneg_left t hd]
  have hP : R x y z u ≤ P x y z u := by
    unfold P
    linarith only [err,mul_le_mul_of_nonneg_right ua Rpos.le,
      mul_le_mul_of_nonneg_left hR.le hd]
  refine ⟨u,su,Rpos.trans_le hP,?_⟩
  unfold Q
  have bp : 0 ≤ u + b x y z := by linarith only [hd,ub]
  linarith only [Rpos,mul_le_mul_of_nonneg_left hP bp,
    mul_le_mul_of_nonneg_right ub Rpos.le,
    mul_le_mul_of_nonneg_right (le_abs_self (d x z)) Rpos.le]

private theorem later (f : ℝ → ℝ) (s t : ℝ) (cont : Continuous f) (st : s < t)
    (h : f s < 0) (g : 0 < f t) : ∃ u, s < u ∧ f u = 0 := by
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc st.le cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f s) (f t) from ⟨h.le,g.le⟩)
  exact ⟨u,lt_of_le_of_ne hu.1 (fun eq => h.ne (eq ▸ e)),e⟩

theorem P_after (x y z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) (hp : P x y z s < 0) :
    ∃ u, s < u ∧ P x y z u = 0 := by
  obtain ⟨t,st,g,_⟩ := right_endpoint x y z s hz hs
  exact later (P x y z) s t (by unfold P R; fun_prop) st hp g

theorem Q_after (x y z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) (hp : Q x y z s < 0) :
    ∃ u, s < u ∧ Q x y z u = 0 := by
  obtain ⟨t,st,_,g⟩ := right_endpoint x y z s hz hs
  exact later (Q x y z) s t (by unfold Q P R; fun_prop) st hp g

assert_kernel_only P_after
assert_kernel_only Q_after

end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
