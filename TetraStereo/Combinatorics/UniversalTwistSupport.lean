import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.HexagonOrbitFrame

/-! # Cyclic extremes of any number of transverse directions

A positive half-plane admits a real slope chart. Its two extremes
are input directions, including in the presence of ties. An oriented
supporting ray and absence of antipodes suffice to recover the open
half-plane. All determinants use the same directed axis.
-/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip Filter
open scoped InnerProductSpace Topology

variable {ι : Type} {axis : V} {U : ι → V}

def Support (axis : V) (U : ι → V) : Prop :=
  ∃ w : V, ⟪axis,w⟫_ℝ = 0 ∧ ∀ i, 0 < ⟪w,U i⟫_ℝ

def Anchor (axis : V) (U : ι → V) : Prop :=
  ∃ x, ∀ i, 0 ≤ det axis (U x) (U i)

private theorem chart (a w x y : V) (h : ⟪a,w⟫_ℝ = 0) :
    ‖w‖^2 * det a x y =
    ⟪w,x⟫_ℝ * det a w y - ⟪w,y⟫_ℝ * det a w x := by
  have e : ‖w‖^2 * det a x y =
      ⟪w,x⟫_ℝ * det a w y - ⟪w,y⟫_ℝ * det a w x + ⟪a,w⟫_ℝ * det w x y := by
    rw [← real_inner_self_eq_norm_sq]
    have ip (p q : V) : ⟪p,q⟫_ℝ = p 0*q 0 + p 1*q 1 + p 2*q 2 := by
      simp [PiLp.inner_apply,Fin.sum_univ_succ]; ring
    simp only [ip,det]
    ring
  rwa [h,zero_mul,add_zero] at e

theorem Support.extremes [Fintype ι] [Nonempty ι] (h : Support axis U) :
    ∃ x y, (∀ i, 0 ≤ det axis (U x) (U i) ∧ 0 ≤ det axis (U i) (U y)) ∧
      (0 < det axis (U x) (U y) ∨ ∀ i, det axis (U x) (U i) = 0) := by
  obtain ⟨w,ort,p⟩ := h
  have wp : 0 < ‖w‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    rintro rfl
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa using p i
  let f (i : ι) := det axis w (U i) / ⟪w,U i⟫_ℝ
  have le (i j) : f i ≤ f j ↔ 0 ≤ det axis (U i) (U j) := by
    rw [← mul_nonneg_iff_of_pos_left wp,chart _ _ _ _ ort]
    unfold f
    rw [div_le_div_iff₀ (p i) (p j)]
    constructor <;> intro e <;> linarith
  obtain ⟨x,_,mn⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  obtain ⟨y,_,mx⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  refine ⟨x,y,fun i => ⟨(le _ _).mp (mn i (Finset.mem_univ _)),
    (le _ _).mp (mx i (Finset.mem_univ _))⟩,?_⟩
  by_cases e : 0 < det axis (U x) (U y)
  · exact Or.inl e
  right
  have fxy : f y ≤ f x := by
    apply (le _ _).mpr
    rw [show det axis (U y) (U x) = -det axis (U x) (U y) by unfold det; ring]
    linarith
  intro i
  have u := (le i x).mp ((mx i (Finset.mem_univ _)).trans fxy)
  rw [show det axis (U i) (U x) = -det axis (U x) (U i) by unfold det; ring] at u
  linarith only [u,(le _ _).mp (mn i (Finset.mem_univ _))]

theorem Support.anchor [Fintype ι] [Nonempty ι] (h : Support axis U) : Anchor axis U := by
  obtain ⟨x,_,g,_⟩ := h.extremes
  exact ⟨x,fun i => (g i).1⟩

theorem normal_dot (a b c : V) : ⟪cp a b,c⟫_ℝ = det a b c := by
  simp [cp,det,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem axis_dot (a b : V) : ⟪a,cp a b⟫_ℝ = 0 := by
  rw [real_inner_comm,normal_dot]
  unfold det
  ring

theorem Anchor.support [Fintype ι] (h : Anchor axis U)
    (ne : axis ≠ 0) (norm : ∀ i, ‖U i‖ = 1)
    (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) (anti : ∀ i j, -1 < ⟪U i,U j⟫_ℝ) :
    Support axis U := by
  obtain ⟨x,west⟩ := h
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      0 < det axis (U x) (U i) + t*⟪U x,U i⟫_ℝ := by
    rw [eventually_all]
    intro i
    rcases (west i).eq_or_lt with z|p
    · have g := HexagonOrbit.mixed_gram axis (U x) (U i) axis (U x) (U i)
      rw [← z,orth,orth,real_inner_comm (U x) (U i),real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm,norm] at g
      have ax : 0 < ‖axis‖^2 := sq_pos_of_pos (norm_pos_iff.mpr ne)
      have e : 1-⟪U x,U i⟫_ℝ^2 = 0 :=
        (mul_eq_zero.mp (show ‖axis‖^2 * (1-⟪U x,U i⟫_ℝ^2) = 0 by linarith only [g])).resolve_left ax.ne'
      have one : ⟪U x,U i⟫_ℝ = 1 := by nlinarith [anti x i]
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [← z,one] using (show 0 < t from ht)
    have c : ContinuousAt (fun t : ℝ => det axis (U x) (U i) + t*⟪U x,U i⟫_ℝ) 0 := by
      fun_prop
    exact c.continuousWithinAt.eventually (lt_mem_nhds (by simpa using p))
  obtain ⟨t,ht⟩ := near.exists
  refine ⟨cp axis (U x) + t • U x,?_,fun i => ?_⟩
  · rw [inner_add_right,axis_dot,real_inner_smul_right,orth]; ring
  rw [inner_add_left,normal_dot,real_inner_smul_left]
  exact ht i

assert_kernel_only Support.extremes
assert_kernel_only Support.anchor
assert_kernel_only Anchor.support
end TetraStereo.Combinatorics.Universal.Twist
