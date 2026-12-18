import TetraStereo.Combinatorics.UniversalMolResonancePhaseReentry

/-! # Sharp window for a return to the singlet at positive exchange -/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

/-- Three strictly ordered, positive couplings. Each selected phase
is exclusive. A degeneracy cannot count as a transition. -/
def Returns (x y : ℝ) : Prop :=
  ∃ a b c, 0 < a ∧ a < b ∧ b < c ∧
    (GroundSpin x y a 0 0 ∧ ¬ GroundSpin x y a 0 1) ∧
    (GroundSpin x y b 0 1 ∧ ¬ GroundSpin x y b 0 0) ∧
    (GroundSpin x y c 0 0 ∧ ¬ GroundSpin x y c 0 1)

private theorem start_below (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 < z)
    (h : y ≤ x/2) (ht : z ≤ turn x) : probe x y z < 0 := by
  have tx := (turn_bounds x hx).2.2.1
  have zx : z < x := by linarith only [ht,hx,tx]
  have hc : 0 ≤ 9*x^2 - 26*x*z - 19*z^2 := by
    rcases ht.eq_or_lt with e|l
    · rw [e,turn_eq]
    linarith only [curve_vertex x z,vertex_pos x z hz l]
  have neg := rise_half x z hz zx hc
  rcases h.eq_or_lt with e|l
  · rwa [e]
  exact lt_of_not_ge fun p => neg.not_ge (step x z y _ hz zx hy l p).le

theorem window (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    Returns x y ↔ x/2 < y ∧ y < (5*Real.sqrt 85 - 23)*x/38 := by
  rw [← peak_formula]
  constructor
  · rintro ⟨a,b,_,ha,hab,_,⟨sa,_⟩,sb,_⟩
    have hb := ha.trans hab
    have peak_bound := (triplet_possible x y hx hy).mp ⟨b,hb,sb⟩
    have pb := mt (zero_field x y b hx.le hy hb).1.mpr sb.2
    have bx : b < x := by
      by_contra! le
      apply pb
      unfold test
      rcases le.eq_or_lt with eq|lt
      · simp only [eq, lt_self_iff_false, if_false, if_true]
        exact le_max_left _ _
      rw [if_pos lt]
      exact zero_le_one
    have ax := hab.trans bx
    have pa := (zero_field x y a hx.le hy ha).1.mp sa
    rw [test,if_neg (not_lt.mpr ax.le),if_neg ax.ne'] at pa
    rw [test,if_neg (not_lt.mpr bx.le),if_neg bx.ne'] at pb
    refine ⟨lt_of_not_ge ?_,peak_bound⟩
    intro le
    rcases le_total a (turn x) with ht|ht
    · exact (start_below x y a hx hy ha le ht).not_ge pa
    have hh : y ≤ (x+5*a)/4 := by unfold peak at peak_bound; linarith
    rw [scalar_probe _ _ _ hh] at pa
    rw [scalar_probe _ _ _ (by linarith only [hh,hab])] at pb
    exact pb (pa.trans (scalar_z_step x y a b hx hy ht hab bx.le hh).le)
  rintro ⟨h,lt⟩
  obtain ⟨l,u,hl,hlt,htu,hu,_,_,wins⟩ := reentry x y hx h lt
  obtain ⟨t,_,tx,_⟩ := turn_bounds x hx
  obtain ⟨a,b,_⟩ := wins (l/2) (by linarith) (by linarith)
  obtain ⟨c,d,_⟩ := wins (turn x) t (by linarith)
  obtain ⟨e,f,_⟩ := wins ((u+x)/2) (by linarith) (by linarith)
  refine ⟨l/2,turn x,(u+x)/2,by linarith,by linarith,by linarith,?_⟩
  rw [a,b,c,d,e,f]
  exact ⟨⟨Or.inl (by linarith),fun h => (show l/2 < l by linarith).not_ge h.1⟩,
    ⟨⟨hlt.le,htu.le⟩,not_or.mpr ⟨hlt.not_ge,htu.not_ge⟩⟩,
    ⟨Or.inr (by linarith),fun h => (show u < (u+x)/2 by linarith).not_ge h.2⟩⟩

/-- A rational slice between the first two cuts of Figure 4. -/
theorem example_055 : Returns 1 (11/20) := by
  rw [window _ _ (by norm_num) (by norm_num)]
  have r : 9 < Real.sqrt 85 := Real.lt_sqrt_of_sq_lt (by norm_num)
  constructor <;> linarith

assert_kernel_only window
assert_kernel_only example_055
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
