import TetraStereo.Combinatorics.UniversalMolResonancePhaseShiftAux

/-!
# Comparing the two low blocks when x > z > 0

Work in the reversed energy s = A - E. Above max(0,ell), a nonnegative
quartic stays strictly positive as s increases. The proof compares Q/(s+b)
at two points by cross multiplication. It never divides by a spectral gap.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

private def N (x y z s : ℝ) := (s+b x y z)*(s+a x y z) - d x z

private theorem combine (x y z s : ℝ) :
    Q x y z s = N x y z s * R x y z s + 2*d x z*(ell x y z-s)*(s+b x y z) := by
  unfold Q P N
  ring

private theorem room (x y z s : ℝ) (hy : 0 ≤ y) (hz : 0 < z) (h : z < x) (hs : 0 ≤ s) :
    0 < s+b x y z ∧ 0 < N x y z s ∧ 0 < 4*z*N x y z s - 2*d x z*(s+b x y z) := by
  have hb : z < s+b x y z := by unfold b; linarith
  have hp := hz.trans hb
  have he := sub_pos.mpr h
  have hN : (x-z)*(s+b x y z) < N x y z s := by
    have ha : 2*(x-z) ≤ s+a x y z := by unfold a; linarith
    unfold N d
    linarith only [mul_le_mul_of_nonneg_left ha hp.le, mul_lt_mul_of_pos_left hb he]
  refine ⟨hp,(mul_pos he hp).trans hN,?_⟩
  unfold d
  linarith only [mul_lt_mul_of_pos_left hN hz, mul_pos hz (mul_pos he hp)]

private theorem compare (x y z s u : ℝ) :
    Q x y z u * (s+b x y z) - Q x y z s * (u+b x y z) =
      (u-s) * (((s+b x y z)*(u+b x y z) + d x z)*R x y z s +
      (s+b x y z)*((u+s)*N x y z u +
        (4*z*N x y z u - 2*d x z*(u+b x y z)))) := by
  rw [combine,combine]
  unfold N R
  ring

/-- On the upper half-line Q ≥ 0 forces R ≥ 0, so also P ≥ 0. -/
theorem supporting (x y z s : ℝ) (hy : 0 ≤ y) (hz : 0 < z) (h : z < x)
    (hs : 0 ≤ s) (he : ell x y z ≤ s) (hq : 0 ≤ Q x y z s) : 0 ≤ R x y z s := by
  obtain ⟨hb,hn,_⟩ := room x y z s hy hz h hs
  have hd : 0 < d x z := mul_pos hz (sub_pos.mpr h)
  rw [combine] at hq
  apply nonneg_of_mul_nonneg_right _ hn
  exact le_trans hq (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)) hb.le))

/-- Both determinants are positive beyond a nonnegative test. -/
theorem beyond (x y z s u : ℝ) (hy : 0 ≤ y) (hz : 0 < z) (h : z < x)
    (hs : 0 ≤ s) (he : ell x y z ≤ s) (hq : 0 ≤ Q x y z s) (hu : s < u) :
    0 < Q x y z u ∧ 0 < P x y z u := by
  have hu' := hs.trans hu.le
  have hd : 0 < d x z := mul_pos hz (sub_pos.mpr h)
  obtain ⟨hb,_,_⟩ := room x y z s hy hz h hs
  obtain ⟨hb',hn,hk⟩ := room x y z u hy hz h hu'
  have hr := supporting x y z s hy hz h hs he hq
  have l : 0 < Q x y z u * (s+b x y z) - Q x y z s * (u+b x y z) := by
    rw [compare]
    apply mul_pos (sub_pos.mpr hu)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (add_pos (mul_pos hb hb') hd).le hr)
      (mul_pos hb (add_pos_of_nonneg_of_pos (mul_nonneg (add_nonneg hu' hs) hn.le) hk))
  have q := pos_of_mul_pos_left
    (lt_of_le_of_lt (mul_nonneg hq hb'.le) (sub_pos.mp l)) hb.le
  have hr' := supporting x y z u hy hz h hu' (he.trans hu.le) q.le
  exact ⟨q,pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg hd.le hr') (sub_pos.mp q)) hb'.le⟩

/-- At a quartic root, the position relative to ell gives the sign of P. -/
theorem at_root (x y z s : ℝ) (hy : 0 ≤ y) (hz : 0 < z) (h : z < x)
    (hs : 0 ≤ s) (hq : Q x y z s = 0) :
    (s < ell x y z → P x y z s < 0) ∧
    (s = ell x y z → P x y z s = 0) ∧
    (ell x y z < s → 0 < P x y z s) := by
  obtain ⟨_,hn,_⟩ := room x y z s hy hz h hs
  have hd : 0 < d x z := mul_pos hz (sub_pos.mpr h)
  have hid : N x y z s * P x y z s = 2*d x z^2*(s-ell x y z) := by
    unfold Q at hq
    unfold N P
    unfold P at hq
    linear_combination (s+a x y z)*hq
  have hd' : 0 < 2*d x z^2 := by positivity
  refine ⟨fun he => ?_,fun he => ?_,fun he => ?_⟩
  · exact neg_of_mul_neg_right (hid.trans_lt (mul_neg_of_pos_of_neg hd' (sub_neg.mpr he))) hn.le
  · apply (mul_eq_zero.mp _).resolve_left hn.ne'
    rw [hid,he,sub_self,mul_zero]
  · exact pos_of_mul_pos_right (hid.symm ▸ mul_pos hd' (sub_pos.mpr he) :
      0 < N x y z s * P x y z s) hn.le

assert_kernel_only beyond
assert_kernel_only at_root
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
