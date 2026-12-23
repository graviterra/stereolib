import TetraStereo.Engine.RingRotorSplitCaptureLabels
import TetraStereo.Engine.RingRotorSplitMatrixProbeLaw

/-! # Joint testing of fixed level errors and the ordered response packet -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance tagTestSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance tagTestBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral

open Launch (Bath)
variable {ι : Type} [Fintype ι] {t : ι → ℝ}

def reuse (j : ι → ℕ) (w : ℕ → ℝ) := fun i => w (j i)

omit [Fintype ι] in
theorem reuse_meas (j : ι → ℕ) : Measurable (reuse j) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (j i)

theorem tagged_integral {j : ι → ℕ} {P : ℕ → Packet} {p : Packet}
    {Y : ℕ → Bath → (ι → ℝ)} (hY : ∀ n, Measurable (Y n))
    (hp : Tendsto P atTop (𝓝 p))
    (hy : Tendsto (β := ProbabilityMeasure ((ι → ℝ)))
      (fun n => ⟨(source (N n)).map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable⟩)
      atTop (𝓝 ⟨Arc.noiseLaw.map (reuse j),
        Measure.isProbabilityMeasure_map (reuse_meas j).aemeasurable⟩)) (φ : ProbeTest ι) :
    Tendsto (fun n => ∫ w, φ (P n,Y n w) ∂source (N n)) atTop
      (𝓝 (labelValue φ p j)) := by
  let Z (y : (ι → ℝ)) := (p,y)
  letI : IsProbabilityMeasure (Arc.noiseLaw.map (reuse j)) :=
    Measure.isProbabilityMeasure_map (reuse_meas j).aemeasurable
  have hz : Measurable Z := measurable_const.prodMk measurable_id
  have hu (n) : Measurable fun w => (P n,Y n w) := measurable_const.prodMk (hY n)
  have h := from_panel (μ := fun n => source (N n))
    (G := fun _ _ => univ) hY hu hz hy (fun _ _ _ _ => le_rfl)
    (fun _ => by simp) (ae_of_all _ fun _ _ hr _ _ hw => (hp.comp hr).prodMk_nhds hw)
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ
  simp only [ProbabilityMeasure.coe_mk] at hm
  simp_rw [integral_map (hu _).aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    Measure.map_map hz (reuse_meas j),
    integral_map (hz.comp (reuse_meas j)).aemeasurable φ.continuous.measurable.aestronglyMeasurable] at hm
  exact hm

assert_kernel_only tagged_integral
end TetraStereo.Engine.RingSaddle.Wiener
