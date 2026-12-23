import TetraStereo.Engine.RingRotorSplitKineticStep

/-! # Identification of the actual infinite position law on the observation grid -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

theorem align (ht : 0 < t) (X : ℕ → Initial) (z : Bath)
    (hX : ∀ j, X (j+1) = advance t (X j) (z j)) (i k : ℕ) :
    (machine ht).path (grid t) i (X 0).1 (X 0).2 z k = (X (k+1)).1 := by
  induction k generalizing i X z with
  | zero =>
    rw [Scheme.path_cons,hX]
    simp [push,machine,grid,advance]
  | succ k ih =>
    let Y := fun j => X (j+1)
    have h := ih Y (rest z) (fun j => hX (j+1)) (i+1)
    dsimp only [Y] at h
    rw [Scheme.path_cons]
    rw [hX 0] at h
    simp only [push,machine,grid,advance,add_zero] at h ⊢
    exact h

def sample (B : ℝ → Ω → ℝ) (x : Initial) (t : ℝ) (ω : Ω) : Record :=
  fun j => (state B x t ω (j+1)).1

def observation (μ : Measure Ω) (B : ℝ → Ω → ℝ) (q t v : ℝ) :=
  μ.map (sample B (q,v) t)

omit [IsProbabilityMeasure μ] in
theorem sample_eq (H : Wiener.Process μ ℱ B) (ht : 0 < t) (x : Initial) :
    sample B x t = (machine ht).path (grid t) 0 x.1 x.2 ∘ white B t := by
  funext ω k
  have h := align ht _ _ (state_step H ht x ω) 0 k
  have he : state B x t ω 0 = x := by
    simp [state,endpoint,flow,memory,H.start]
  rw [he] at h
  exact h.symm

theorem observation_eq (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q v : ℝ) :
    observation μ B q t v = (machine ht).full (grid t) q ((noiseV t)⁻¹*v) := by
  rw [observation,sample_eq H ht,
    ← Measure.map_map (Scheme.path_meas ..) (white_meas H ht),white_stream H ht,Scheme.full,
    show (machine ht).σ * ((noiseV t)⁻¹*v) = v from mul_inv_cancel_left₀ (hv ht).ne' _]

assert_kernel_only sample_eq
assert_kernel_only observation_eq
end TetraStereo.Engine.RingSaddle.Kinetic
