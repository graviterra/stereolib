import TetraStereo.Combinatorics.UniversalMolClarSixEightCore

/-! # Moving a single anchor off the axis while retaining the open conditions
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Complex

def window : Set ℂ :=
  {z | z ∉ core} ∩ {z | Correct (points (z^2))} ∩
  {z | RealSection 7 (insert z core)} ∩
  {z | ∀ j : column, RealSection 6 (insert z (core.erase j.val))}

theorem window_open : IsOpen window := by
  have o : IsOpen {z | z ∉ core} := core.finite_toSet.isClosed.isOpen_compl
  have p : IsOpen {z | Correct (points (z^2))} :=
    correct_open.preimage (point_cont.comp (continuous_id.pow 2))
  unfold window
  apply ((o.inter p).inter (insert_open 7 core)).inter
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => insert_open _ _

theorem window_at : I ∈ window := by
  refine ⟨⟨⟨?_,show Correct (points (I^2)) from by rw [I_sq];exact tangent⟩,top⟩,
    fun j => cut j.property⟩
  intro h
  rcases mem_union.mp h with a|b
  · exact notMem_erase _ _ a
  exact disjoint_left.mp (upright_disjoint 7 packet_above) first b

theorem perturbation : ∃ z ∈ window, 0 < z.im ∧ 0 < (z^2).im := by
  obtain ⟨r,p,e⟩ := Metric.isOpen_iff.mp window_open I window_at
  let x := r/2
  have h : 0 < x := half_pos p
  refine ⟨(x : ℂ) + I,e ?_,by simp,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact half_lt_self p
  rw [pow_two,Complex.mul_im]
  simpa using add_pos h h

assert_kernel_only perturbation
end
end TetraStereo.Clar.Six.Eight
