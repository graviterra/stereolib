import TetraStereo.Engine.RingRotorSplitMissingTail

/-! # Exact Gaussian innovations on deterministic intervals of a single Wiener path -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

def later (ℱ : Filtration ℝ m) (s : ℝ) : Filtration ℝ m where
  seq t := ℱ (s+t)
  mono' _ _ h := ℱ.mono (add_le_add_right h _)
  le' _ := ℱ.le _

def delta (B : ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) := B (s+t) ω - B s ω

omit [IsProbabilityMeasure μ] in
theorem shifted (H : Wiener.Process μ ℱ B) (hs : 0 ≤ s) :
    Wiener.Process μ (later ℱ s) (delta B s) := by
  have eq (t u : ℝ) : (fun ω => delta B s u ω - delta B s t ω) =
      fun ω => B (s+u) ω - B (s+t) ω := by ext; unfold delta; ring
  constructor
  · intro ω
    simp [delta]
  · intro t ht
    exact (H.adapted _ (add_nonneg hs ht)).sub
      ((H.adapted _ hs).mono (ℱ.mono (le_add_of_nonneg_right ht)) le_rfl)
  · intro ω
    exact ((H.continuous ω).comp (continuous_const.add continuous_id)).sub continuous_const
  · intro t u ht htu
    rw [eq,H.increments _ _ (add_nonneg hs ht) (by linarith),add_sub_add_left_eq_sub]
  · intro t u ht htu Y hY
    rw [eq]
    exact H.independent _ _ (add_nonneg hs ht) (by linarith) Y hY

def block (B : ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) :=
  pairNoise (futureNoise (fun r => B r ω) s) t

omit [IsProbabilityMeasure μ] in
theorem block_known (H : Wiener.Process μ ℱ B) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Measurable[ℱ (s+t)] (block B s t) :=
  pair_known (shifted H hs) ht

theorem block_law (H : Wiener.Process μ ℱ B) (hs : 0 ≤ s) (ht : 0 < t) :
    μ.map (block B s t) =
      (gaussianReal 0 ((1-exp (-t)^2)/2).toNNReal).prod
        (gaussianReal 0 (t-2*shear t).toNNReal) :=
  Missing.OU.pair_law (shifted H hs) ht

theorem block_fresh (H : Wiener.Process μ ℱ B) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {A : Type*} [MeasurableSpace A] {X : Ω → A} (hx : Measurable[ℱ s] X) :
    IndepFun X (block B s t) μ := by
  let f := fun y : Missing.OU.Path => ((y t).2,(y t).1 - shear t * (y t).2)
  have hf : Measurable f := by unfold f; fun_prop
  have he : f ∘ forcing B s = block B s t := by
    ext ω <;> simp [f,forcing,max_eq_left ht,block,pairNoise,flow]
  rw [← he]
  exact (forcing_independent H hs hx).comp measurable_id hf

assert_kernel_only block_law
assert_kernel_only block_fresh
end TetraStereo.Engine.RingSaddle.Kinetic
