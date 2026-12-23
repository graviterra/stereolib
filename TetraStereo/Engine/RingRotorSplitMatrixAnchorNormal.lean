import TetraStereo.Engine.RingRotorSplitMatrixAnchorModel

/-! # Normalized finite and infinite innovation scores have the same covariance formula -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor

open Launch (normal)
open Launch.FiniteShift (standard)
variable {ι : Type} [Fintype ι]

open Spectral
open Launch (stream bath Bath)
open Inverse (Pair infoAt record info_pos record_pos)
open TetraStereo.Engine.RingSaddle.Profile (energy)

namespace Horizon

def raw : Horizon → ℝ → Bath → ℝ
  | finite p xs => fun s => Vary.linear (noise s) (p::xs)
  | infinite S k => fun s => fullVector S (noise_pos s) k

theorem raw_law (H : Horizon) (s c : ι → ℝ) :
    H.source.map (fun ω => ∑ i, c i * H.raw (s i) ω) =
      gaussianReal 0 (∑ i, ∑ j, c i * c j * kernel H.info (s i) (s j)).toNNReal := by
  cases H with
  | infinite S k => exact full_projection S s c k
  | finite p xs =>
    have he (u v : ℝ) : kernel (record (p::xs)) u v = shared u v (p::xs) := by
      have hv : 0 < amplitude u + amplitude v := add_pos (exp_pos _) (exp_pos _)
      rw [kernel,div_eq_iff hv.ne',mul_comm (shared ..),
        shared_identity]
    simp only [info,he]
    exact (mix_law s c (p::xs)).2

theorem standardize (H : Horizon) (t : ℝ) (ω : Bath) :
    H.Z t ω = H.raw t ω / √(H.info (noise t)) := by
  cases H <;> rfl

theorem gaussian (H : Horizon) (s : ι → ℝ) :
    Gaussian (H.panel s) (fun i j => H.corr (s i) (s j)) := by
  intro c
  let b := fun j => c j / √(H.info (noise (s j)))
  have he : linear c ∘ (fun ω i => H.Z (s i) ω) = fun ω => ∑ i, b i * H.raw (s i) ω := by
    funext ω
    exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [H.standardize]; unfold b; ring
  change (H.source.map (fun ω i => H.Z (s i) ω)).map (linear c) = _
  rw [Measure.map_map (by unfold linear; fun_prop) (by fun_prop),he,H.raw_law]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [← H.ratio]
  unfold b
  ring

assert_kernel_only raw_law
assert_kernel_only gaussian
end Horizon
end TetraStereo.Engine.RingSaddle.Vary.Anchor
