import TetraStereo.Engine.RingRotorSplitCaptureProbe

/-! # Attaching deterministic records to the law of the local errors -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
open Launch (Bath)
local instance joinedMeasSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance joinedBorelSpace : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem display_integral {P : ℕ → Packet} {p : Packet}
    {Y : ℕ → Bath → Display k} (hY : ∀ n, Measurable (Y n))
    (hp : Tendsto P atTop (𝓝 p))
    (hy : Tendsto (β := ProbabilityMeasure (Display k))
      (fun n => ⟨(source (N n)).map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable⟩)
      atTop (𝓝 ⟨(standard (Fin (k+1))).map limiting,
        Measure.isProbabilityMeasure_map limiting_meas.aemeasurable⟩)) (φ : Test k) :
    Tendsto (fun n => ∫ w, φ (P n,Y n w) ∂source (N n)) atTop
      (𝓝 (∫ w, φ (p,limiting w) ∂standard (Fin (k+1)))) := by
  let Z (y : Display k) := (p,y)
  letI : IsProbabilityMeasure ((standard (Fin (k+1))).map limiting) :=
    Measure.isProbabilityMeasure_map limiting_meas.aemeasurable
  have hz : Measurable Z := measurable_const.prodMk measurable_id
  have hu (n) : Measurable fun w => (P n,Y n w) := measurable_const.prodMk (hY n)
  have h := from_panel (μ := fun n => source (N n))
    (G := fun _ _ => univ) hY hu hz hy (fun _ _ _ _ => le_rfl)
    (fun _ => by simp) (ae_of_all _ fun _ _ hr _ _ hw => (hp.comp hr).prodMk_nhds hw)
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ
  simp only [ProbabilityMeasure.coe_mk] at hm
  simp_rw [integral_map (hu _).aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    Measure.map_map hz limiting_meas,
    integral_map (hz.comp limiting_meas).aemeasurable φ.continuous.measurable.aestronglyMeasurable] at hm
  exact hm

assert_kernel_only display_integral
end TetraStereo.Engine.RingSaddle.Vary.Anchor
