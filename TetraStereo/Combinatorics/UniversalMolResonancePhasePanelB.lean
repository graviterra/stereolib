import TetraStereo.Combinatorics.UniversalMolResonancePhasePanelBAux
import TetraStereo.Combinatorics.UniversalMolResonancePhaseDiagram
import TetraStereo.Combinatorics.UniversalMolResonancePhasePlateaus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Sqrt

/-!
# Isolating the low levels at the parameters of Figure 2(b)

The exchange constants and the zero-field expression of equation (20)
are transcribed from arXiv:2011.12266v1. Use the shifted coordinate
u = −7/4 − E. Only two blocks have levels with nonnegative u. Each
relevant determinant changes sign across a rational bracket, and its
scaled polynomial is increasing on this half-line.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.PanelB
noncomputable section

def cubic (u : ℝ) := 8000*u^3 + 26000*u^2 + 17100*u - 657
def quartic (u : ℝ) := 80000*u^4 + 380000*u^3 + 544200*u^2 + 228090*u - 10233

private def A := matrices 1 (1/2) (3/10)

private theorem scalar (M : Matrix (Fin 1) (Fin 1) ℝ) (E : ℝ) :
    Mode M E ↔ E = M 0 0 := by
  rw [mode_iff_det, Matrix.det_fin_one]
  simp [sub_eq_zero]
  exact eq_comm

private theorem mode2 (u : ℝ) : Mode (A 2) (-7/4-u) ↔ cubic u = 0 := by
  change Mode (n := 3) (A 2) _ ↔ _
  rw [mode_iff_det,Matrix.det_fin_three]
  simp only [A,matrices,cx,cy,cz,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,show (2 : Fin 3) = Fin.succ 1 by rfl,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  norm_num [Fin.ext_iff]
  unfold cubic
  constructor <;> intro h <;> linarith only [h]

private theorem mode6 (u : ℝ) (hu : 0 ≤ u) : ¬ Mode (A 6) (-7/4-u) := by
  change ¬ Mode (n := 2) (A 6) _
  rw [mode_iff_det,Matrix.det_fin_two]
  norm_num [A,matrices,cx,cy,cz,Matrix.one_apply]
  intro h
  linarith only [h,hu,sq_nonneg u]

set_option maxHeartbeats 1800000 in
private theorem mode7 (u : ℝ) : Mode (A 7) (-7/4-u) ↔ quartic u = 0 := by
  change Mode (n := 4) (A 7) _ ↔ _
  rw [mode_iff_det,det4]
  simp only [A,matrices,cx,cy,cz,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,show (3 : Fin 4) = Fin.succ 2 by rfl,show (2 : Fin 4) = Fin.succ 1 by rfl,
    show (2 : Fin 3) = Fin.succ 1 by rfl,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  norm_num [Fin.ext_iff]
  unfold quartic
  constructor <;> intro h <;> linarith only [h]

theorem singlet (u : ℝ) (hu : 0 ≤ u) :
    (-7/4-u) ∈ energies (matrices 1 (1/2) (3/10)) 0 ↔ cubic u = 0 := by
  refine ⟨?_,fun h => ⟨2,rfl,(mode2 u).mpr h⟩⟩
  rintro ⟨b,hb,mode⟩
  have blocks : ∀ b, spin b = 0 → b = 0 ∨ b = 1 ∨ b = 2 := by decide +kernel
  rcases blocks b hb with rfl | rfl | rfl
  · rw [scalar] at mode
    norm_num [matrices,cx,cy,cz] at mode
    linarith
  · rw [scalar] at mode
    norm_num [matrices,cx,cy,cz] at mode
    linarith
  exact (mode2 u).mp mode

theorem triplet (u : ℝ) (hu : 0 ≤ u) :
    (-7/4-u) ∈ energies (matrices 1 (1/2) (3/10)) 1 ↔ quartic u = 0 := by
  refine ⟨?_,fun h => ⟨7,rfl,(mode7 u).mpr h⟩⟩
  rintro ⟨b,hb,mode⟩
  have blocks : ∀ b, spin b = 1 → b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 :=
    by decide +kernel
  rcases blocks b hb with rfl | rfl | rfl | rfl | rfl
  · rw [scalar] at mode
    norm_num [matrices,cx,cy,cz] at mode
    linarith
  · rw [scalar] at mode
    norm_num [matrices,cx,cy,cz] at mode
    linarith
  · rw [scalar] at mode
    norm_num [matrices,cx,cy,cz] at mode
    linarith
  · exact (mode6 u hu mode).elim
  exact (mode7 u).mp mode

/-- The sign change supplies a level. Monotonicity excludes every lower one. -/
private theorem bracket (s : Fin 4) (p : ℝ → ℝ) (a b : ℝ)
    (modes : ∀ u, 0 ≤ u → ((-7/4-u) ∈ energies (matrices 1 (1/2) (3/10)) s ↔ p u = 0))
    (cont : Continuous p) (mono : MonotoneOn p (Set.Ici 0))
    (ha : 0 ≤ a) (hab : a ≤ b) (pa : p a < 0) (pb : 0 < p b) :
    -7/4-b < low 1 (1/2) (3/10) s ∧ low 1 (1/2) (3/10) s < -7/4-a := by
  have least : IsLeast (energies (matrices 1 (1/2) (3/10)) s) (low 1 (1/2) (3/10) s) :=
    bottom_isLeast _ _
  constructor
  · by_contra! bad
    let u := -7/4 - low 1 (1/2) (3/10) s
    have bu : b ≤ u := by unfold u; linarith only [bad]
    have hb := ha.trans hab
    have hu := hb.trans bu
    have eq : p u = 0 := (modes u hu).mp (by
      unfold u
      rw [sub_sub_cancel]
      exact least.1)
    exact (pb.trans_le (mono hb hu bu)).ne eq.symm
  obtain ⟨u,hu,h⟩ := intermediate_value_Icc hab cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p a) (p b) from ⟨pa.le,pb.le⟩)
  have au : a < u := lt_of_le_of_ne hu.1 (fun e => pa.ne (e ▸ h))
  exact lt_of_le_of_lt (least.2 ((modes u (ha.trans hu.1)).mpr h)) (sub_lt_sub_left au _)

theorem singlet_bounds :
    -1786385555861/10^12 < low 1 (1/2) (3/10) 0 ∧
    low 1 (1/2) (3/10) 0 < -1786385555860/10^12 := by
  have cont : Continuous cubic := by unfold cubic; fun_prop
  have mono : MonotoneOn cubic (Set.Ici 0) := by
    intro u hu v _ h
    change 0 ≤ u at hu
    unfold cubic
    gcongr
  have b := bracket 0 cubic (36385555860/10^12) (36385555861/10^12) singlet cont mono
    (by norm_num) (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
  norm_num at b ⊢
  exact b

theorem triplet_bounds :
    -1790781781156/10^12 < low 1 (1/2) (3/10) 1 ∧
    low 1 (1/2) (3/10) 1 < -1790781781155/10^12 := by
  have cont : Continuous quartic := by unfold quartic; fun_prop
  have mono : MonotoneOn quartic (Set.Ici 0) := by
    intro u hu v _ h
    change 0 ≤ u at hu
    unfold quartic
    gcongr
  have b := bracket 1 quartic (40781781155/10^12) (40781781156/10^12) triplet cont mono
    (by norm_num) (by norm_num) (by norm_num [quartic]) (by norm_num [quartic])
  norm_num at b ⊢
  exact b

/-- The energy labelled FI1₄, Eq. (20) of arXiv:2011.12266v1. -/
def proposed (x y z B : ℝ) : ℝ :=
  -B - x/2 + y/2 - z - Real.sqrt (9*x^2 - 10*x*z + 5*z^2)/2

theorem proposed_value (B : ℝ) :
    proposed 1 (1/2) (3/10) B = -B - (11+Real.sqrt 645)/20 := by
  unfold proposed
  rw [show (9*1^2 - 10*1*(3/10) + 5*(3/10)^2 : ℝ) = 645 / 10^2 by norm_num,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 645),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
  ring

/-- At zero field the proposed energy lies below all four spin sectors. -/
theorem below_spectrum : proposed 1 (1/2) (3/10) 0 < -9/5 ∧
    ∀ s, -9/5 < low 1 (1/2) (3/10) s := by
  constructor
  · rw [proposed_value]
    have h : 25 < Real.sqrt 645 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith only [h]
  intro s
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases4 s with rfl | rfl | rfl | rfl
  · linarith only [singlet_bounds.1]
  · linarith only [triplet_bounds.1]
  · rw [spin_two _ _ _ (by norm_num)]
    norm_num
  · rw [spin_three]
    norm_num

/-- The crossing between the lowest triplet and quintet at positive field. -/
theorem crossing :
    1540781781155/10^12 < low 1 (1/2) (3/10) 2 - low 1 (1/2) (3/10) 1 ∧
    low 1 (1/2) (3/10) 2 - low 1 (1/2) (3/10) 1 < 1540781781156/10^12 := by
  have h : low 1 (1/2) (3/10) 2 = -1/4 := by
    rw [spin_two _ _ _ (by norm_num)]
    norm_num
  rw [h]
  constructor <;> linarith only [triplet_bounds.1,triplet_bounds.2]

/-- The exact zero-temperature sectors in panel (b), with all boundary ties. -/
theorem intervals (B : ℝ) :
    ¬ GroundSpin 1 (1/2) (3/10) B 0 ∧
    (GroundSpin 1 (1/2) (3/10) B 1 ↔ |B| ≤ low 1 (1/2) (3/10) 2 - low 1 (1/2) (3/10) 1) ∧
    (GroundSpin 1 (1/2) (3/10) B 2 ↔
      low 1 (1/2) (3/10) 2 - low 1 (1/2) (3/10) 1 ≤ |B| ∧ |B| ≤ 39/20) ∧
    (GroundSpin 1 (1/2) (3/10) B 3 ↔ 39/20 ≤ |B|) := by
  let e := low 1 (1/2) (3/10)
  have negative : e 1 - e 0 < 0 := by
    unfold e
    linarith only [triplet_bounds.2,singlet_bounds.1]
  have last : e 3 - e 2 = 39/20 := by
    unfold e
    rw [high_gap _ _ _ (by norm_num)]
    norm_num
  have a : e 1 - e 0 ≤ e 2 - e 1 := by
    apply negative.le.trans
    unfold e
    linarith only [crossing.1]
  have b : e 2 - e 1 ≤ e 3 - e 2 := by
    rw [last]
    unfold e
    linarith only [crossing.2]
  have smaller := negative.trans_le (abs_nonneg B)
  simp only [diagram]
  rw [plateau_zero e B a b,plateau_one e B a b,plateau_two e B a b,
    plateau_three e B a b,last]
  exact ⟨not_le.mpr smaller,⟨And.right,fun h => ⟨smaller.le,h⟩⟩,Iff.rfl,Iff.rfl⟩

/-- At B/J₁ = 1.55 the only ground spin is two. -/
theorem at_155 (s : Fin 4) : GroundSpin 1 (1/2) (3/10) (31/20) s ↔ s = 2 := by
  obtain ⟨zero,one,two,three⟩ := intervals (31/20)
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases4 s with rfl | rfl | rfl | rfl
  · exact iff_of_false zero (by decide)
  · rw [one,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 31/20)]
    exact iff_of_false (not_le.mpr (by linarith only [crossing.2])) (by decide)
  · rw [two,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 31/20)]
    exact iff_of_true ⟨by linarith only [crossing.2],by norm_num⟩ rfl
  · rw [three,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 31/20)]
    exact iff_of_false (by norm_num) (by decide)

/-- The proposed spin-one expression and the actual lowest aligned
spin-one energy lie on opposite sides of the spin-two level at 1.55. -/
theorem ordering_at_155 :
    proposed 1 (1/2) (3/10) (31/20) < low 1 (1/2) (3/10) 2 - 2*(31/20) ∧
    low 1 (1/2) (3/10) 2 - 2*(31/20) < low 1 (1/2) (3/10) 1 - 31/20 := by
  constructor
  · rw [proposed_value,spin_two _ _ _ (by norm_num)]
    have h := below_spectrum.1
    rw [proposed_value] at h
    norm_num
    linarith only [h]
  · linarith only [crossing.2]

assert_kernel_only singlet
assert_kernel_only triplet
assert_kernel_only singlet_bounds
assert_kernel_only triplet_bounds
assert_kernel_only proposed_value
assert_kernel_only below_spectrum
assert_kernel_only crossing
assert_kernel_only intervals
assert_kernel_only at_155
assert_kernel_only ordering_at_155
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.PanelB
