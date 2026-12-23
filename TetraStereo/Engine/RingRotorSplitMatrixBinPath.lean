import TetraStereo.Engine.RingRotorSplitMatrixBinDense

/-! # Conditional path kernel for arbitrary measurable molecular schedules -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral
open Launch (Bath)
open TetraStereo.Engine.RingSaddle.Profile (energy)
open TetraStereo.Engine.RingSaddle.Profile.Block (tail covers tail_eval)
variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι]

variable {a : ℝ} (ha : 0 < a) {S : Ω → ℕ → ℝ} {N : Option ℕ} (hn : covers 1 N)
    (hm : ∀ i, Measurable (fun ω => S ω i))

local instance binPathSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance binPathBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

include hm in
theorem conditional_path :
    Measurable (fun ω => (source N).map (actualPath ha (S ω) hn)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hs := sample_embedding.measurableSet_image.mpr hA
  have he (ω : Ω) :
      (source N).map (actualPath ha (S ω) hn) A =
      (source N).map (densePanel ha (S ω) N) (sample '' A) := by
    change _ = (source N).map (sample ∘ actualPath ha (S ω) hn) (sample '' A)
    rw [← Measure.map_map sample_embedding.measurable (actualPath_meas ha (S ω) hn),
      Measure.map_apply sample_embedding.measurable hs,sample_embedding.injective.preimage_image]
  simp only [he]
  exact (Measure.measurable_coe hs).comp (conditional_dense ha hn hm)

include hm hn in
theorem conditional_test {A : Set C(ℝ,ℝ)} (hA : MeasurableSet A) :
    Measurable fun ω => (source N).real {w | actualPath ha (S ω) hn w ∈ A} := by
  have h := (Measure.measurable_coe hA).comp (conditional_path ha hn hm)
  change Measurable (fun ω => (source N).map (actualPath ha (S ω) hn) A) at h
  convert h.ennreal_toReal using 1
  funext ω
  change _ = ((source N).map (actualPath ha (S ω) hn) A).toReal
  rw [Measure.map_apply (actualPath_meas ha (S ω) hn) hA]
  rfl

include hm hn in
omit [Fintype ι] in
theorem conditional_count_law (l r : ι → ℝ) :
    Measurable (fun ω => (source N).map (fun w i =>
      Mesh.roots (fun t => trajectory ha (S ω) N t w) (l i) (r i))) := by
  let g := fun f : C(ℝ,ℝ) => fun i => Mesh.roots f (l i) (r i)
  have hg : Measurable g := measurable_pi_lambda _ fun _ => Mesh.roots_measurable _ _
  simp_rw [show ∀ ω, (fun w i => Mesh.roots (fun t => trajectory ha (S ω) N t w) (l i) (r i)) =
    g ∘ actualPath ha (S ω) hn from fun _ => rfl]
  simp_rw [fun ω => (Measure.map_map hg (actualPath_meas ha (S ω) hn) (μ := source N)).symm]
  exact (Measure.measurable_map _ hg).comp (conditional_path ha hn hm)

assert_kernel_only conditional_path
assert_kernel_only conditional_test
assert_kernel_only conditional_count_law
end TetraStereo.Engine.RingSaddle.Vary.Anchor
