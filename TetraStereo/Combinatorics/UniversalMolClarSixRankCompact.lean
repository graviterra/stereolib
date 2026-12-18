import TetraStereo.Combinatorics.UniversalMolClarSixRankDichotomy

/-! # Normalized orthogonal conjugate pairs in a code form a compact set
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum
variable {J : Type*} [Fintype J]

theorem energy_eq (x : J → ℂ) : energy (vector x) = ∑ i, ‖x i‖ ^ 2 := by
  simp [energy,vector,Complex.normSq_eq_norm_sq]

theorem energy_continuous : Continuous (fun x : J → ℂ => energy (vector x)) := by
  simp only [energy_eq]
  fun_prop

theorem energy_bound {x : J → ℂ} (h : energy (vector x) = 1) : x ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have s : ‖x i‖^2 ≤ 1 := by
    rw [←h,energy_eq]
    exact single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  nlinarith

theorem rivals_closed : IsClosed {v : (J → ℂ) × (J → ℂ) | Rivals v.1 v.2} := by
  have e : {v : (J → ℂ) × (J → ℂ) | Rivals v.1 v.2} =
      {v | flip v.1 = v.2} ∩ {v | energy (vector v.1) = 1} ∩
      {v | energy (vector v.2) = 1} ∩ {v | form v.1 v.2 eye = 0} := by
    ext v
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff]
    exact ⟨fun h => ⟨⟨⟨funext h.conjugate,h.left⟩,h.right⟩,h.orthogonal⟩,
      fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨congrFun a,b,c,d,Menu.distinct b d⟩⟩
  rw [e]
  have a : Continuous (fun v : (J → ℂ) × (J → ℂ) => flip v.1) := by
    unfold flip
    fun_prop
  have b : Continuous (fun v : (J → ℂ) × (J → ℂ) => form v.1 v.2 eye) := by
    simp only [form_eye]
    fun_prop
  exact (((isClosed_eq a continuous_snd).inter
    (isClosed_eq (energy_continuous.comp continuous_fst) continuous_const)).inter
    (isClosed_eq (energy_continuous.comp continuous_snd) continuous_const)).inter
    (isClosed_eq b continuous_const)

def pairs (A : Submodule ℂ (J → ℂ)) :=
  {v : (J → ℂ) × (J → ℂ) | Rivals v.1 v.2} ∩
    ((A : Set (J → ℂ)) ×ˢ (A : Set (J → ℂ)))

theorem pairs_compact (A : Submodule ℂ (J → ℂ)) : IsCompact (pairs A) := by
  have k := isCompact_closedBall (0 : J → ℂ) 1
  have c := A.closed_of_finiteDimensional
  exact (k.prod k).of_isClosed_subset (rivals_closed.inter (c.prod c)) fun _ m =>
    ⟨energy_bound m.1.left,energy_bound m.1.right⟩

assert_kernel_only pairs_compact
end
end TetraStereo.Clar.Six.Rank
