import TetraStereo.Combinatorics.UniversalMolResonancePhaseCusp
import TetraStereo.Combinatorics.UniversalMolResonancePhaseRise

/-!
# Reentrant ground spin under variation of intertriangle exchange

For every x/2 < y < peak x, two and only two crossings occur in
0 < z < x. The lower crossing belongs to the common-root conic. The
upper one is a tie with the scalar singlet. Both boundaries are included.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

private theorem left_cond (x z : ℝ) (hz : 0 < z) (ht : z ≤ turn x) :
    0 ≤ 9*x^2 - 26*x*z - 19*z^2 := by
  rcases ht.eq_or_lt with h|h
  · rw [h,turn_eq]
  linarith only [curve_vertex x z,vertex_pos x z hz h]

private theorem toward (x y z w : ℝ) (hy : 0 ≤ y) (hz : 0 < z) (hzw : z < w)
    (hw : w ≤ turn x) (hx : w < x) (hq : probe x y z ≤ 0) : probe x y w < 0 := by
  exact rise_nonpos x y z w hz hzw hx (left_cond x w (hz.trans hzw) hw) hy hq

private theorem far_side (x y z w : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hp : y ≤ peak x) (hz : turn x ≤ z) (hzw : z < w) (hw : w ≤ x) :
    probe x y z < probe x y w := by
  unfold peak at hp
  have f : y ≤ (x+5*z)/4 := by linarith only [hz,hp]
  rw [scalar_probe _ _ _ f,scalar_probe _ _ _ (by linarith only [f,hzw])]
  exact scalar_z_step x y z w hx hy hz hzw hw f

private theorem right_end (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hp : y < x) :
    0 < probe x y x := by
  rw [scalar_probe _ _ _ (by linarith only [hx,hp])]
  have eq : Q x y x 0 = (2*x+y)*y*(3*x^2+y*(x-y)) := by
    unfold Q P R d r a b
    ring
  rw [eq]
  have h := sub_pos.mpr hp
  positivity

theorem two_roots (x y : ℝ) (hx : 0 < x) (hy : x/2 < y) (hp : y < peak x) :
    ∃ l u, 0 < l ∧ l < turn x ∧ turn x < u ∧ u < x ∧
      probe x y l = 0 ∧ probe x y u = 0 := by
  obtain ⟨ht,_,htx,_,hpx⟩ := turn_bounds x hx
  have tx : turn x < x := by linarith only [htx,hx]
  have py : 0 < y := by linarith only [hx,hy]
  have qp := at_peak x hx
  have qt : probe x y (turn x) < 0 :=
    (cut_order x _ _ _ ht tx (py.trans hp).le qp py.le).1.mpr hp
  let z := min (turn x) (min (x/10) (y-x/2))
  have hz : 0 < z := lt_min ht (lt_min (by positivity) (sub_pos.mpr hy))
  have qz := (rise_near_zero x y z hx hy hz (min_le_right _ _)).2.2
  obtain ⟨l,hl,ql⟩ := intermediate_value_Icc' (show z ≤ turn x from min_le_left _ _)
    (continuous_z x y).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (probe x y (turn x)) (probe x y z) from ⟨qt.le,qz.le⟩)
  have qx := right_end x y hx py (hp.trans hpx)
  obtain ⟨u,hu,qu⟩ := intermediate_value_Icc tx.le (continuous_z x y).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (probe x y (turn x)) (probe x y x) from ⟨qt.le,qx.le⟩)
  exact ⟨l,u,hz.trans_le hl.1,lt_of_le_of_ne hl.2 (fun e => qt.ne (e ▸ ql)),
    lt_of_le_of_ne hu.1 (fun e => qt.ne (e ▸ qu)),lt_of_le_of_ne hu.2
      (fun e => qx.ne' (e ▸ qu)),ql,qu⟩

theorem two_signs (x y l u z : ℝ) (hy : 0 ≤ y) (hp : y ≤ peak x)
    (hl : 0 < l) (hlt : l < turn x) (htu : turn x < u) (hu : u < x)
    (ql : probe x y l = 0) (qu : probe x y u = 0)
    (hz : 0 < z) (hzx : z < x) :
    (0 ≤ probe x y z ↔ z ≤ l ∨ u ≤ z) ∧ (probe x y z ≤ 0 ↔ l ≤ z ∧ z ≤ u) := by
  have hx := hz.trans hzx
  rcases le_total z (turn x) with ht|ht
  · have zu := ht.trans_lt htu
    rcases lt_trichotomy z l with a|a|a
    · have p : 0 < probe x y z := lt_of_not_ge fun n =>
        ql.ge.not_gt (toward x y z l hy hz a hlt.le (hlt.trans (htu.trans hu)) n)
      exact ⟨iff_of_true p.le (Or.inl a.le),iff_of_false p.not_ge (fun e => a.not_ge e.1)⟩
    · subst z
      exact ⟨iff_of_true ql.ge (Or.inl le_rfl),iff_of_true ql.le ⟨le_rfl,zu.le⟩⟩
    have p := toward x y l z hy hl a ht hzx ql.le
    exact ⟨iff_of_false p.not_ge (not_or.mpr ⟨a.not_ge,zu.not_ge⟩),iff_of_true p.le ⟨a.le,zu.le⟩⟩
  have lz := hlt.trans_le ht
  rcases lt_trichotomy z u with a|a|a
  · have p := (far_side x y z u hx hy hp ht a hu.le).trans_eq qu
    exact ⟨iff_of_false p.not_ge (not_or.mpr ⟨lz.not_ge,a.not_ge⟩),iff_of_true p.le ⟨lz.le,a.le⟩⟩
  · subst z
    exact ⟨iff_of_true qu.ge (Or.inr le_rfl),iff_of_true qu.le ⟨lz.le,le_rfl⟩⟩
  have p := qu.symm.trans_lt (far_side x y u z hx hy hp htu.le a hzx.le)
  exact ⟨iff_of_true p.le (Or.inr a.le),iff_of_false p.not_ge (fun e => a.not_ge e.2)⟩

theorem reentry (x y : ℝ) (hx : 0 < x) (hy : x/2 < y) (hp : y < peak x) :
    ∃ l u, 0 < l ∧ l < turn x ∧ turn x < u ∧ u < x ∧
      D x y l = 0 ∧ Q x y u 0 = 0 ∧
      ∀ z, 0 < z → z < x →
        (GroundSpin x y z 0 0 ↔ z ≤ l ∨ u ≤ z) ∧
        (GroundSpin x y z 0 1 ↔ l ≤ z ∧ z ≤ u) ∧
        ¬ GroundSpin x y z 0 2 ∧ ¬ GroundSpin x y z 0 3 := by
  obtain ⟨l,u,hl,hlt,htu,hu,ql,qu⟩ := two_roots x y hx hy hp
  have py : 0 ≤ y := by linarith only [hx,hy]
  have lx := hlt.trans (htu.trans hu)
  have hcurve := ((rise_iff x y l hl lx py (left_cond x l hl hlt.le)).mp ql.ge).1
  have sc : y ≤ (x+5*u)/4 := by unfold peak at hp; linarith only [htu,hp]
  refine ⟨l,u,hl,hlt,htu,hu,?_,?_,?_⟩
  · rw [curve_probe _ _ _ hcurve] at ql
    exact (curve_sign x y l hl lx hcurve).2.1.mp ql
  · rwa [← scalar_probe _ _ _ sc]
  intro z hz hzx
  obtain ⟨a,b,c⟩ := zero_field x y z hx.le py hz
  rw [test,if_neg (not_lt.mpr hzx.le),if_neg hzx.ne'] at a b
  obtain ⟨p,q⟩ := two_signs x y l u z py hp.le hl hlt htu hu ql qu hz hzx
  exact ⟨a.trans p,b.trans q,c⟩

assert_kernel_only two_roots
assert_kernel_only two_signs
assert_kernel_only reentry
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
