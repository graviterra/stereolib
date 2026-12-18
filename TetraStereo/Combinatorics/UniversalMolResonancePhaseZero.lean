import TetraStereo.Combinatorics.UniversalMolResonancePhaseLaw
import TetraStereo.Combinatorics.UniversalMolResonancePhaseShift
import TetraStereo.Combinatorics.UniversalMolResonancePhaseAfter
import TetraStereo.Combinatorics.UniversalMolResonancePhaseLeft
import TetraStereo.Combinatorics.UniversalMolResonancePhaseRight

/-!
# A root-free zero-field decision

The sign of the test is exactly the sign of the first field. It uses
polynomial evaluations and order comparisons only. At the seam x = z,
the degenerate factors must be retained.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

def probe (x y z : ℝ) := Q x y z (max 0 (ell x y z))

def test (x y z : ℝ) :=
  if x < z then (1 : ℝ) else if x = z then max 0 (y*r x y z) else probe x y z

private theorem below (x y z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s)
    (hp : P x y z s < 0) : low x y z 0 < A x y z - s := by
  obtain ⟨u,hu,h⟩ := P_after x y z s hz hs hp
  exact lt_of_le_of_lt (low_zero_le x y z u h) (sub_lt_sub_left hu _)

/-- A quartic root above the test point has a strictly lower energy
than either singlet block. -/
theorem triplet_first (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 < z)
    (h : z < x) (hq : probe x y z < 0) : low x y z 1 < low x y z 0 := by
  have hx := (hz.trans h).le
  obtain ⟨u,hu,q⟩ := Q_after x y z _ hz (le_max_left 0 (ell x y z)) hq
  obtain ⟨hu0,hue⟩ := max_lt_iff.mp hu
  have p := (at_root x y z u hy hz h hu0.le q).2.2 hue
  have l := (le_low_zero x y z u hx hy hz hu0.le).mpr fun v hv =>
    (beyond x y z u v hy hz h hu0.le hue.le q.ge hv).2.ne'
  refine lt_of_le_of_lt (low_one_le x y z u q) (lt_of_le_of_ne l ?_)
  intro e
  rcases low_zero_root x y z hx hy hz with a|a
  · linarith only [a,e,hu0]
  rw [← e,sub_sub_cancel] at a
  exact p.ne' a

theorem coincident (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 < z)
    (h : z < x) (hq : probe x y z = 0) :
    low x y z 0 = A x y z - max 0 (ell x y z) ∧
    low x y z 1 = A x y z - max 0 (ell x y z) := by
  have hx := (hz.trans h).le
  have h0 := le_max_left (0 : ℝ) (ell x y z)
  have he := le_max_right (0 : ℝ) (ell x y z)
  have both := fun u => beyond x y z _ u hy hz h h0 he hq.ge
  refine ⟨le_antisymm ?_ ((le_low_zero x y z _ hx hy hz h0).mpr
    fun u hu => (both u hu).2.ne'),le_antisymm (low_one_le x y z _ hq)
      ((le_low_one x y z _ hx hy hz h0).mpr fun u hu => (both u hu).1.ne')⟩
  rcases le_total (ell x y z) 0 with a|a
  · rw [max_eq_left a,sub_zero]
    exact low_zero_le_A x y z
  exact low_zero_le x y z _ ((at_root x y z _ hy hz h h0 hq).2.1 (max_eq_right a))

theorem singlet_first (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 < z)
    (h : z < x) (hq : 0 < probe x y z) : low x y z 0 < low x y z 1 := by
  by_contra! opp
  have l := opp.trans (low_zero_le_A x y z)
  have hv := sub_nonneg.mpr l
  have eq := low_one_root x y z (hz.trans h).le hy hz l
  have h0 := le_max_left (0 : ℝ) (ell x y z)
  have he := le_max_right (0 : ℝ) (ell x y z)
  rcases lt_trichotomy (max 0 (ell x y z)) (A x y z - low x y z 1) with lt|e|gt
  · exact (beyond x y z _ _ hy hz h h0 he hq.le lt).1.ne' eq
  · rw [← e] at eq
    exact hq.ne' eq
  have k := (lt_max_iff.mp gt).resolve_left (not_lt.mpr hv)
  have u := below x y z _ hz hv ((at_root x y z _ hy hz h hv eq).1 k)
  rw [sub_sub_cancel] at u
  exact u.not_ge opp

theorem left_gap (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (h : x < z) : low x y z 0 < low x y z 1 := by
  by_contra! opp
  have l := opp.trans (low_zero_le_A x y z)
  have hv := sub_nonneg.mpr l
  have eq := low_one_root x y z hx hy hz l
  obtain ⟨u,hu,p⟩ := left x y z _ hx hy hz h hv eq
  linarith only [opp,hu,below x y z _ hz (hv.trans hu) p]

theorem seam (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) (h : x = z) :
    low x y z 0 ≤ low x y z 1 ∧ (low x y z 1 ≤ low x y z 0 ↔ y * r x y z ≤ 0) := by
  have l := low_zero_le_A x y z
  constructor
  · rcases le_total (low x y z 1) (A x y z) with a|a
    · have root := (diagonal x y z _ hy hz h (sub_nonneg.mpr a)).mp
        (low_one_root x y z hx hy hz a)
      simpa only [sub_sub_cancel] using low_zero_le x y z _ root
    exact l.trans a
  rw [← diagonal_exists x y z hy hz h]
  constructor
  · intro opp
    have a := opp.trans l
    exact ⟨_,sub_nonneg.mpr a,(diagonal x y z _ hy hz h (sub_nonneg.mpr a)).mp
      (low_one_root x y z hx hy hz a)⟩
  rintro ⟨s,hs,p⟩
  rcases low_zero_root x y z hx hy hz with h0|hp
  · have q := (diagonal x y z s hy hz h hs).mpr p
    linarith only [hs,h0,low_one_le x y z s q]
  have q := (diagonal x y z _ hy hz h (sub_nonneg.mpr l)).mpr hp
  simpa only [sub_sub_cancel] using low_one_le x y z _ q

/-- The sign of the first crossing without diagonalization. -/
theorem sign_law (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    (0 ≤ firstField x y z ↔ 0 ≤ test x y z) ∧
    (firstField x y z ≤ 0 ↔ test x y z ≤ 0) := by
  rw [firstField,sub_nonneg,sub_nonpos]
  unfold test
  split
  · rename_i h
    have a := left_gap x y z hx hy hz h
    exact ⟨iff_of_true a.le zero_le_one,iff_of_false a.not_ge (by norm_num)⟩
  split
  · rename_i h
    obtain ⟨p,q⟩ := seam x y z hx hy hz h
    rw [q,max_le_iff]
    exact ⟨iff_of_true p (le_max_left _ _), (and_iff_right le_rfl).symm⟩
  rename_i hn he
  have h := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm he)
  rcases lt_trichotomy (probe x y z) 0 with a|a|a
  · have k := triplet_first x y z hy hz h a
    exact ⟨iff_of_false k.not_ge a.not_ge,iff_of_true k.le a.le⟩
  · obtain ⟨u,v⟩ := coincident x y z hy hz h a
    rw [u,v,a]
    exact ⟨iff_of_true le_rfl le_rfl,iff_of_true le_rfl le_rfl⟩
  have k := singlet_first x y z hy hz h a
  exact ⟨iff_of_true k.le a.le,iff_of_false k.not_ge a.not_ge⟩

theorem zero_field (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    (GroundSpin x y z 0 0 ↔ 0 ≤ test x y z) ∧
    (GroundSpin x y z 0 1 ↔ test x y z ≤ 0) ∧
    ¬ GroundSpin x y z 0 2 ∧ ¬ GroundSpin x y z 0 3 := by
  obtain ⟨a,b,c,d⟩ := nonnegative_diagram x y z 0 hx hy hz.le
  obtain ⟨p,q⟩ := sign_law x y z hx hy hz
  have l : 0 < middleField x y z := by
    unfold middleField
    linarith only [hx,hy,hz,(widths x y z hx hy hz.le).1]
  have k := lt_trans l ((opens_iff x y z hx hy hz.le).mpr hz)
  rw [a,b,c,d,abs_zero,p,q]
  simp [l.le,not_le.mpr l,not_le.mpr k]

assert_kernel_only triplet_first
assert_kernel_only coincident
assert_kernel_only singlet_first
assert_kernel_only left_gap
assert_kernel_only seam
assert_kernel_only sign_law
assert_kernel_only zero_field
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
