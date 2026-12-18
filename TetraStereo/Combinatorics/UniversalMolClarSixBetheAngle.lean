import TetraStereo.Combinatorics.UniversalMolClarSixBetheMiranda

/-! # The phase of a variable on a line parallel to the real axis
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Filter Topology Real
variable {L : Type*} [Fintype L]

def angle (x : ℝ) := π / 2 - arctan x

theorem angle_cont : Continuous angle := continuous_const.sub continuous_arctan

theorem angle_left (x : ℝ) : 0 < angle x := sub_pos.mpr (arctan_lt_pi_div_two x)

theorem angle_right (x : ℝ) : angle x < π := by
  unfold angle
  linarith [neg_pi_div_two_lt_arctan x]

theorem angle_neg (x : ℝ) : angle (-x) = π - angle x := by
  rw [angle,angle,arctan_neg]
  ring

theorem angle_zero : angle 0 = π/2 := by simp [angle]

theorem angle_limit : Tendsto angle atTop (𝓝 0) := by
  have e : Tendsto arctan atTop (𝓝 (π / 2)) :=
    tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  simpa [angle] using (tendsto_const_nhds (x := π/2)).sub e

def field (t : L → ℝ) (x : ℝ) := ∑ i, angle (x - t i)

theorem field_neg (t : L → ℝ) (x : ℝ) :
    field t (-x) = Fintype.card L * π - field (-t) x := by
  have w (i : L) : angle (-x - t i) = π - angle (x - (-t) i) := by
    rw [←angle_neg,Pi.neg_apply]
    congr 1
    ring
  unfold field
  simp_rw [w]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]

theorem field_limit (t : L → ℝ) : Tendsto (field t) atTop (𝓝 0) := by
  have e (i : L) : Tendsto (fun x => angle (x - t i)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using angle_limit.comp
      (tendsto_atTop_add_const_right atTop (-(t i)) tendsto_id)
  simpa [field] using tendsto_finset_sum univ (fun i _ => e i)

theorem distant (t : L → ℝ) :
    ∃ B : ℝ, 0 < B ∧ field t B < π/2 ∧ Fintype.card L * π - π/2 < field t (-B) := by
  obtain ⟨B,p,q,r⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((field_limit t).eventually (gt_mem_nhds (half_pos pi_pos))).and
    ((field_limit (-t)).eventually (gt_mem_nhds (half_pos pi_pos))))).exists
  exact ⟨B,p,q,by rw [field_neg];linarith⟩

assert_kernel_only distant
end
end TetraStereo.Clar.Six.Bethe
