import TetraStereo.Combinatorics.UniversalOrbitPuckerArcs

/-!
# The sign labels exactly two chiral path components in the lab

A proper alignment can always be performed within one marked class.
After alignment, interpolation in a half plane supplies the remaining
segment of the path. Both signs occur.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

open HexagonStrip HexagonCage UniversalStereo Mirror
open scoped unitInterval

theorem align_path {x y : Axes} (hx : x ∈ chiralSpace) (m : Proper (decode x) (decode y)) :
    JoinedIn chiralSpace x y := by
  obtain ⟨A,b,ha,match'⟩ := m
  obtain ⟨R,r0,r1,hc⟩ := Shape.rotationPath A ha
  let move := fun (t : I) i => R t (decode x i) + (t : ℝ) • b
  have c : Continuous (fun t => encode (move t)) := by
    refine continuous_pi ?_
    rintro ⟨i,j⟩
    have h : Continuous (fun t => move t i) :=
      (hc (fun _ => decode x i) continuous_const).add (by fun_prop)
    exact (PiLp.continuous_apply 2 _ j).comp h
  have h0 : encode (move 0) = x := by
    funext i
    simp [encode,move,r0]
    rfl
  have h1 : encode (move 1) = y := by
    funext i
    simp [encode,move,r1,match']
    rfl
  refine ⟨⟨⟨_,c⟩,h0,h1⟩,fun t => ?_⟩
  have h : Proper (decode x) (move t) :=
    ⟨R t,(t : ℝ) • b,rotate_direct r0 hc t,fun _ => rfl⟩
  have e : orbit paired false x = orbit paired false (encode (move t)) :=
    proper_orbit (by rw [decode_encode]; exact h)
  refine ⟨(in_space _).mpr ?_,fun eq => hx.2 (e.trans (eq.trans (orbit_neg e).symm))⟩
  change Realizes constraints (decode (encode (move t)))
  rw [decode_encode]
  exact (Plane.proper_realizes h constraints).mp ((in_space _).mp hx.1)

theorem flatten {p : Axes} (h : p ∈ chiralSpace) :
    ∃ r ∈ level 1, hand p = hand (place r) ∧ JoinedIn chiralSpace p (place r) := by
  obtain ⟨x,y,z,w,g,a⟩ := align ((in_space _).mp h.1)
  have e : Proper (decode p) (decode (place ((x,w),(y,z)))) := by
    rw [place,decode_encode]; exact a
  exact ⟨_,g,delta_proper e,align_path h e⟩

theorem component_iff {p q : Axes} (hp : p ∈ chiralSpace) (hq : q ∈ chiralSpace) :
    JoinedIn chiralSpace p q ↔ 0 < hand p * hand q := by
  constructor
  · intro path
    have valid : ∀ x ∈ chiralSpace, hand x ≠ 0 := fun _ h => (gate_iff h.1).mp h.2
    have same : 0 < hand p ↔ 0 < hand q := ⟨same_sign hand_cont.continuousOn valid path,
      same_sign hand_cont.continuousOn valid path.symm⟩
    rcases lt_or_gt_of_ne (valid p hp) with n|s
    · exact mul_pos_of_neg_of_neg n
        (lt_of_le_of_ne (le_of_not_gt (mt same.mpr n.not_gt)) (valid q hq))
    exact mul_pos s (same.mp s)
  intro h
  obtain ⟨a,ha,e,u⟩ := flatten hp
  obtain ⟨b,hb,f,v⟩ := flatten hq
  rw [e,f] at h
  exact u.trans ((arcs ha hb h).trans v.symm)

theorem two_components :
    ∃ p ∈ chiralSpace, ∃ q ∈ chiralSpace, ¬ JoinedIn chiralSpace p q ∧
      ∀ r ∈ chiralSpace, JoinedIn chiralSpace p r ∨ JoinedIn chiralSpace q r := by
  have a : sample ∈ chiralSpace := ⟨sample_mem,sample_chiral⟩
  have b : -sample ∈ chiralSpace := ⟨(mirror_path sample_mem).target_mem,
    fun h => sample_chiral (by simpa using h.symm)⟩
  have pos : 0 < hand sample := by
    rw [hand,sample,decode_encode,hand_pose,sub_zero]; positivity
  refine ⟨_,a,_,b,?_,?_⟩
  · rw [component_iff a b,hand_neg]
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos pos.le (neg_nonpos.mpr pos.le))
  intro r hr
  rw [component_iff a hr,component_iff b hr,hand_neg]
  exact ((gate_iff hr.1).mp hr.2).lt_or_gt.symm.imp (mul_pos pos)
    (mul_pos_of_neg_of_neg (neg_neg_of_pos pos))

assert_kernel_only align_path
assert_kernel_only flatten
assert_kernel_only component_iff
assert_kernel_only two_components
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
