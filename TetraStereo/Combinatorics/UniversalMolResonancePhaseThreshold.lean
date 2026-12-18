import TetraStereo.Combinatorics.UniversalMolResonancePhaseZero
import TetraStereo.Combinatorics.UniversalMolResonancePhaseScalar
import TetraStereo.Combinatorics.UniversalMolResonancePhaseCurve

/-!
# Exactly one zero-field transition in the base exchange

The sign test passes continuously between two polynomial descriptions.
It has the single-crossing property even when the polynomials themselves
are not monotone. The transition lies strictly between 0 and x.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

theorem scalar_probe (x y z : ℝ) (h : y ≤ (x+5*z)/4) :
    probe x y z = Q x y z 0 := by
  unfold probe
  rw [max_eq_left (show ell x y z ≤ 0 by unfold ell; linarith)]

theorem curve_probe (x y z : ℝ) (h : (x+5*z)/4 ≤ y) :
    probe x y z = Q x y z (ell x y z) := by
  unfold probe
  rw [max_eq_right (show 0 ≤ ell x y z by unfold ell; linarith)]

theorem step (x z y w : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (hyw : y < w) (hq : 0 ≤ probe x y z) : 0 < probe x w z := by
  rcases le_or_gt w ((x+5*z)/4) with hw|hw
  · rw [scalar_probe x w z hw]
    rw [scalar_probe x y z (hyw.le.trans hw)] at hq
    exact scalar_step x z y w hz h hy hyw hw hq
  rw [curve_probe x w z hw.le]
  rcases le_or_gt ((x+5*z)/4) y with a|a
  · rw [curve_probe x y z a] at hq
    exact curve_step x z y w hz h a hyw hq
  rw [scalar_probe x y z a.le] at hq
  apply curve_step x z _ w hz h le_rfl hw
  rw [← curve_probe _ _ _ le_rfl, scalar_probe _ _ _ le_rfl]
  exact (scalar_step x z y _ hz h hy a le_rfl hq).le

theorem cut_order (x z t y : ℝ) (hz : 0 < z) (h : z < x) (ht : 0 ≤ t)
    (q : probe x t z = 0) (hy : 0 ≤ y) :
    (probe x y z < 0 ↔ y < t) ∧ (probe x y z = 0 ↔ y = t) ∧
    (0 < probe x y z ↔ t < y) := by
  rcases lt_trichotomy y t with l|l|l
  · have v : probe x y z < 0 := lt_of_not_ge (fun p => q.le.not_gt (step x z y t hz h hy l p))
    simp [v,v.ne,not_lt.mpr v.le,l,l.ne,not_lt.mpr l.le]
  · subst y
    simp [q]
  have v := step x z t y hz h ht l q.ge
  simp [v,v.ne',not_lt.mpr v.le,l,l.ne',not_lt.mpr l.le]

theorem continuous_y (x z : ℝ) : Continuous (fun y => probe x y z) := by
  unfold probe Q P R b a r ell
  fun_prop

theorem continuous_z (x y : ℝ) : Continuous (fun z => probe x y z) := by
  unfold probe Q P R b a r ell d
  fun_prop

theorem threshold (x z : ℝ) (hz : 0 < z) (h : z < x) :
    ∃! t, 0 < t ∧ t < x ∧ probe x t z = 0 := by
  have l : probe x 0 z < 0 := curve_zero x z hz h
  have r : 0 < probe x x z := curve_x x z hz h
  obtain ⟨t,ht,qt⟩ := intermediate_value_Icc (hz.trans h).le (continuous_y x z).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (probe x 0 z) (probe x x z) from ⟨l.le,r.le⟩)
  have lt : 0 < t := lt_of_le_of_ne ht.1 (fun e => l.ne (e ▸ qt))
  have tx : t < x := lt_of_le_of_ne ht.2 (fun e => r.ne' (e ▸ qt))
  exact ⟨t,⟨lt,tx,qt⟩,fun y hy => (cut_order x z t y hz h lt.le qt hy.1.le).2.1.mp hy.2.2⟩

/-- Below the cut only spin one wins, above it only spin zero wins.
At the cut both win. Spins two and three are excluded by zero_field. -/
theorem switch (x z : ℝ) (hz : 0 < z) (h : z < x) :
    ∃ t, 0 < t ∧ t < x ∧ ∀ y, 0 ≤ y →
      (GroundSpin x y z 0 0 ↔ t ≤ y) ∧ (GroundSpin x y z 0 1 ↔ y ≤ t) := by
  obtain ⟨t,⟨ht,tx,q⟩,_⟩ := threshold x z hz h
  refine ⟨t,ht,tx,?_⟩
  intro y hy
  obtain ⟨a,b,_⟩ := zero_field x y z (hz.trans h).le hy hz
  obtain ⟨p,_,r⟩ := cut_order x z t y hz h ht.le q hy
  rw [a,b,test,if_neg (not_lt.mpr h.le),if_neg h.ne']
  exact ⟨not_lt.symm.trans ((not_congr p).trans not_lt),
    not_lt.symm.trans ((not_congr r).trans not_lt)⟩

assert_kernel_only step
assert_kernel_only cut_order
assert_kernel_only continuous_y
assert_kernel_only continuous_z
assert_kernel_only threshold
assert_kernel_only switch
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
