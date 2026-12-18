import TetraStereo.Combinatorics.UniversalMolResonancePhaseCuspAux
import TetraStereo.Combinatorics.UniversalMolResonancePhaseThreshold

/-!
# The sharp upper bound on the zero-field triplet region

For fixed x > 0, the critical value of y rises with z until the two
branches meet and falls thereafter. Its maximum is attained exactly
at the meeting point. Both spin sectors are present at this point.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift

theorem at_peak (x : ℝ) (hx : 0 < x) : probe x (peak x) (turn x) = 0 := by
  obtain ⟨tp,_,tx,_⟩ := turn_bounds x hx
  rw [curve_probe x (peak x) (turn x) le_rfl]
  exact (curve_sign x (peak x) (turn x) tp (by linarith) le_rfl).2.1.mpr (turn_curve x)

private theorem vertex_before (x z : ℝ) (hz : 0 < z) (h : z < x) (ht : z ≤ turn x) :
    probe x ((x+5*z)/4) z ≤ 0 := by
  rcases ht.eq_or_lt with e|lt
  · rw [e]
    exact (at_peak x (hz.trans h)).le
  rw [curve_probe x _ _ le_rfl]
  exact ((curve_sign x _ z hz h le_rfl).1.mpr (vertex_pos x z hz lt)).le

private theorem vertex_after (x z : ℝ) (hz : 0 < z) (h : z < x) (ht : turn x ≤ z) :
    0 ≤ probe x ((x+5*z)/4) z := by
  rcases ht.eq_or_lt with e|lt
  · rw [← e]
    exact (at_peak x (hz.trans h)).ge
  have g := mul_pos (sub_pos.mpr lt)
    (show 0 < 26*x+19*(turn x+z) by linarith [(turn_bounds x (hz.trans h)).1])
  have hd : D x ((x+5*z)/4) z < 0 := by
    linarith only [g,curve_vertex x z,turn_eq x]
  rw [curve_probe x _ _ le_rfl]
  exact ((curve_sign x _ z hz h le_rfl).2.2.mpr hd).le

/-- On the conic branch, larger z gives a strictly higher critical y. -/
theorem cut_rises (x z w y u : ℝ) (hz : 0 < z) (hzw : z < w) (hw : w ≤ turn x)
    (hx : w < x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (qy : probe x y z = 0) (qu : probe x u w = 0) : y < u := by
  have wp := hz.trans hzw
  have zx := hzw.trans hx
  apply (cut_order x w u y wp hx hu qu hy).1.mp
  rcases lt_or_ge y ((x+5*w)/4) with lt|le
  · by_contra! q
    exact (vertex_before x w wp hx hw).not_gt (step x w _ _ wp hx hy lt q)
  have le' : (x+5*z)/4 ≤ y := by linarith
  rw [curve_probe _ _ _ le'] at qy
  rw [curve_probe _ _ _ le]
  apply (curve_sign _ _ _ wp hx le).1.mpr
  have hd := (curve_sign _ _ _ hz zx le').2.1.mp qy
  have g := mul_pos (sub_pos.mpr hzw) (show 0 < 12*y-2*x-z-w by linarith)
  unfold D at hd ⊢
  linarith only [hd,g]

/-- On the scalar branch, larger z gives a strictly lower critical y. -/
theorem cut_falls (x z w y u : ℝ) (hz : turn x ≤ z) (hzw : z < w)
    (hw : w < x) (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (qy : probe x y z = 0) (qu : probe x u w = 0) : u < y := by
  have zp := (turn_bounds x hx).1.trans_le hz
  have zx := hzw.trans hw
  have le : y ≤ (x+5*z)/4 := by
    by_contra! gt
    exact qy.le.not_gt (step x z _ _ zp zx (by positivity) gt (vertex_after x z zp zx hz))
  apply (cut_order x w u y (zp.trans hzw) hw hu qu hy).2.2.mp
  rw [scalar_probe x y w (by linarith)]
  rw [scalar_probe _ _ _ le] at qy
  exact qy.symm.trans_lt (scalar_z_step x y z w hx hy hz hzw hw.le le)

theorem cut_peak (x z y : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (qy : probe x y z = 0) : y ≤ peak x ∧ (y = peak x ↔ z = turn x) := by
  have hx := hz.trans h
  obtain ⟨tp,_,tx,py,_⟩ := turn_bounds x hx
  have pp : 0 ≤ peak x := by linarith
  have q := at_peak x hx
  rcases lt_trichotomy z (turn x) with lt|eq|gt
  · have k := cut_rises x z (turn x) y (peak x) hz lt le_rfl (by linarith) hy pp qy q
    exact ⟨k.le,iff_of_false k.ne lt.ne⟩
  · subst z
    have e := (cut_order x _ _ _ hz h pp q hy).2.1.mp qy
    exact ⟨e.le,iff_of_true e rfl⟩
  have k := cut_falls x (turn x) z (peak x) y le_rfl gt h hx pp hy q qy
  exact ⟨k.le,iff_of_false k.ne gt.ne'⟩

/-- For 0 < z < x and y ≥ peak x the singlet always occurs. Only
the meeting point admits a simultaneous spin-one ground state. -/
theorem sharp_peak (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : peak x ≤ y) :
    GroundSpin x y z 0 0 ∧
    (GroundSpin x y z 0 1 ↔ y = peak x ∧ z = turn x) := by
  have hx := hz.trans h
  have py : 0 < peak x := by linarith only [hx,(turn_bounds x hx).2.2.2.1]
  have yp := py.le.trans hy
  obtain ⟨t,⟨tp,_,q⟩,_⟩ := threshold x z hz h
  obtain ⟨le,eq⟩ := cut_peak x z t hz h tp.le q
  obtain ⟨zero,one,_⟩ := zero_field x y z hx.le yp hz
  obtain ⟨neg,_,pos⟩ := cut_order x z t y hz h tp.le q yp
  rw [zero,one,test,if_neg (not_lt.mpr h.le),if_neg h.ne']
  refine ⟨not_lt.mp (fun p => (le.trans hy).not_gt (neg.mp p)),?_⟩
  rw [← not_lt, pos, not_lt]
  exact ⟨fun e => ⟨le_antisymm (e.trans le) hy,eq.mp (le_antisymm le (hy.trans e))⟩,
    fun p => (p.1.trans (eq.mpr p.2).symm).le⟩

/-- Optimizing over all positive intertriangle exchanges, spin one
can be the unique ground sector exactly below the sharp height.
This includes arbitrarily large z and the exceptional face z = x. -/
theorem triplet_possible (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    (∃ z, 0 < z ∧ GroundSpin x y z 0 1 ∧ ¬ GroundSpin x y z 0 0) ↔ y < peak x := by
  constructor
  · rintro ⟨z,hz,_,no⟩
    by_contra! le
    rcases lt_or_ge z x with h|h
    · exact no (sharp_peak x y z hz h le).1
    apply no
    apply (zero_field x y z hx.le hy hz).1.mpr
    unfold test
    rcases h.eq_or_lt with e|lt
    · simp only [e,lt_self_iff_false,if_false,if_true]
      exact le_max_left _ _
    rw [if_pos lt]
    exact zero_le_one
  · intro lt
    obtain ⟨tp,_,tx,py,_⟩ := turn_bounds x hx
    have h : turn x < x := by linarith
    have hp : 0 ≤ peak x := by linarith
    have neg := (cut_order x _ _ _ tp h hp (at_peak x hx) hy).1.mpr lt
    obtain ⟨zero,one,_⟩ := zero_field x y (turn x) hx.le hy tp
    refine ⟨turn x,tp,?_⟩
    rw [zero,one,test,if_neg (not_lt.mpr h.le),if_neg h.ne']
    exact ⟨neg.le,neg.not_ge⟩

assert_kernel_only at_peak
assert_kernel_only cut_rises
assert_kernel_only cut_falls
assert_kernel_only cut_peak
assert_kernel_only sharp_peak
assert_kernel_only triplet_possible

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
