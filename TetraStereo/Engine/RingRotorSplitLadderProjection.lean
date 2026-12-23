import TetraStereo.Engine.RingRotorSplitLadderMix

/-! # The spectral and innovation coordinates give the same Gaussian projections -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

open Launch.FiniteShift (standard)
variable {ι : Type*} [Fintype ι] {κ : Type} [Fintype κ] (E : Experiment κ)
  (s c : ι → ℝ)

def mixture (i : κ ⊕ κ) := ∑ j, c j * E.vector (s j) i

theorem mixture_energy :
    Launch.FiniteShift.energy (mixture E s c) =
      ∑ j, ∑ k, c j*c k*E.covariance (s j) (s k) := by
  have he (i) : (mixture E s c i)^2 = ∑ j, ∑ k, c j*c k*
      (E.vector (s j) i * E.vector (s k) i) := by
    simp only [mixture,sq,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  unfold Launch.FiniteShift.energy
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum,E.vector_inner]

theorem projection_law :
    (standard (κ ⊕ κ)).map (fun y => ∑ i, c i*E.Z (s i) y) =
      gaussianReal 0 (∑ j, ∑ k, c j*c k*E.covariance (s j) (s k)).toNNReal := by
  rw [← mixture_energy,← Launch.FiniteShift.score_law]
  congr 1
  funext y
  simp only [Experiment.Z,Launch.FiniteShift.score,mixture,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

def normalized (xs : List Pair) (t : ℝ) (ω : Bath) :=
  linear (noise t) xs ω / √(record xs (noise t))

theorem common_projection (xs : List Pair) (hi : ∀ t, E.info t = record xs (noise t)) :
    (bath xs.length).map (fun ω => ∑ i, c i*normalized xs (s i) ω) =
      (standard (κ ⊕ κ)).map (fun y => ∑ i, c i*E.Z (s i) y) := by
  let d := fun i => c i / √(record xs (noise (s i)))
  have he : (fun ω => ∑ i, c i*normalized xs (s i) ω) = mix s d xs := by
    funext ω
    exact Finset.sum_congr rfl fun i _ => by unfold normalized d; ring
  rw [he,(mix_law s d xs).2,projection_law]
  have h : spread s d xs = ∑ j, ∑ k, c j*c k*E.covariance (s j) (s k) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hs : 0 < record xs (noise (s j)) := hi (s j) ▸ E.info_pos _
    have ht : 0 < record xs (noise (s k)) := hi (s k) ▸ E.info_pos _
    have hu : 0 < amplitude (s j)+amplitude (s k) := add_pos (exp_pos _) (exp_pos _)
    rw [E.covariance_identity,hi,hi,← shared_identity,sqrt_mul hs.le]
    unfold d
    field_simp
  rw [h]

assert_kernel_only common_projection
end TetraStereo.Engine.RingSaddle.Vary
