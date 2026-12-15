import TetraStereo.Combinatorics.UniversalOrbitPuckerCount

/-! # Exact chiral components of the normalized pentagon

The two open half planes of half-angle coordinates retract to the two
arcs between the symmetric configurations. The sign is independent of
the selected lab frame.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

open HexagonStrip HexagonCage UniversalStereo Mirror
open scoped unitInterval

abbrev chiralSpace := locus paired space
def angleHand (r : Ray) := r.2-r.1
def readRay (r : Ray) := place (hinge (stretch 1 r))

theorem value_arm (p : Ray) :
    hand (place (hinge p)) = 2 * angleHand p * (1-p.1*p.2) /
      ((1+p.1^2)*(1+p.2^2)) := by
  rw [hand,place,decode_encode,hand_pose]
  simp only [hinge,arm,angleHand]
  field_simp
  ring

theorem arm_small {a : ℝ} (h : 0 < (arm a).1) : a^2 < 1 := by
  have t := (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 1+a^2)).mp h
  linarith only [t]

theorem value_sign {p : Ray} (hp : p ∈ curve 1) :
    ∃ a : ℝ, 0 < a ∧ hand (place (hinge p)) = a * angleHand p := by
  have h : Valid (arm p.1).1 (arm p.2).1 (arm p.2).2 (arm p.1).2 := (hinge_iff _ _).mpr hp
  have b : 0 < 1-p.1*p.2 := by
    nlinarith only [arm_small h.positive,arm_small h.swap.positive,sq_nonneg (p.1-p.2)]
  refine ⟨2 * (1-p.1*p.2) / ((1+p.1^2)*(1+p.2^2)),by positivity,?_⟩
  rw [value_arm]
  ring

theorem readRay_mem {r : Ray} (hr : angleHand r ≠ 0) : readRay r ∈ chiralSpace := by
  have hn : r ≠ 0 := by rintro rfl; exact hr (by simp [angleHand])
  have h := stretch_mem (by norm_num : (0:ℝ) < 1) (by norm_num) hn
  have m := place_mem ((hinge_iff _ _).mpr h)
  refine ⟨m,(gate_iff m).mpr ?_⟩
  obtain ⟨a,ha,e⟩ := value_sign h
  rw [e]
  apply mul_ne_zero ha.ne'
  change factor 1 r * r.2 - factor 1 r * r.1 ≠ 0
  rw [← mul_sub]
  exact mul_ne_zero (factor_pos (by norm_num) (by norm_num) hn).ne' hr

theorem arc {p q : Ray} (h : 0 < angleHand p * angleHand q) :
    JoinedIn chiralSpace (readRay p) (readRay q) := by
  let g := fun t : I => (1-t.val) • p + t.val • q
  have c : Continuous g := by unfold g; fun_prop
  have h0 (t : I) : angleHand (g t) ≠ 0 := by
    have e : angleHand (g t) = (1-t.val)*angleHand p + t.val*angleHand q := by
      simp [angleHand,g]
      ring
    rw [e]
    have a : 0 ≤ t.val := t.property.1
    have b : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
    rcases mul_pos_iff.mp h with ⟨u,v⟩|⟨u,v⟩
    · rcases a.eq_or_lt with a|a
      · rw [← a]; simpa using u.ne'
      exact (add_pos_of_nonneg_of_pos (mul_nonneg b u.le) (mul_pos a v)).ne'
    rcases a.eq_or_lt with a|a
    · rw [← a]; simpa using u.ne
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos b u.le)
      (mul_neg_of_pos_of_neg a v)).ne
  have s := (stretch_cont (k := 1) (by norm_num) (by norm_num)).comp_continuous c
    (fun t e => h0 t (by rw [show g t = 0 from e]; simp [angleHand]))
  have r := place_cont.comp (continuous_hinge.comp s)
  refine ⟨⟨⟨_,r⟩,?_,?_⟩,fun t => readRay_mem (h0 t)⟩
  · change readRay (g 0) = _
    simp [g]
  change readRay (g 1) = _
  simp [g]

theorem arcs {p q : Frame} (hp : p ∈ level 1) (hq : q ∈ level 1)
    (h : 0 < hand (place p) * hand (place q)) :
    JoinedIn chiralSpace (place p) (place q) := by
  have charted (r : Frame) (hr : r ∈ level 1) : ∃ s ∈ curve 1, hinge s = r :=
    ⟨slopes r,(hinge_iff _ _).mp (by rw [hinge_slopes (by norm_num) hr]; exact hr),
      hinge_slopes (by norm_num) hr⟩
  obtain ⟨a,ha,rfl⟩ := charted p hp
  obtain ⟨b,hb,rfl⟩ := charted q hq
  obtain ⟨c,hc,e⟩ := value_sign ha
  obtain ⟨d,hd,f⟩ := value_sign hb
  rw [e,f,mul_mul_mul_comm] at h
  have g := arc ((mul_pos_iff_of_pos_left (mul_pos hc hd)).mp h)
  rwa [readRay,readRay,stretch_on_curve (by norm_num) (by norm_num) ha,
    stretch_on_curve (by norm_num) (by norm_num) hb] at g

assert_kernel_only value_arm
assert_kernel_only arm_small
assert_kernel_only value_sign
assert_kernel_only readRay_mem
assert_kernel_only arc
assert_kernel_only arcs
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
