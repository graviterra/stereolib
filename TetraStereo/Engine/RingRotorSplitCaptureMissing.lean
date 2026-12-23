import TetraStereo.Engine.RingRotorSplitCaptureTruth

/-! # Measuring the probability of an unreported crossing from the molecular clock -/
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
local instance missedSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance missedBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : Option ℕ}
    {X : Ω → ℕ → ℝ}

theorem missedMass_meas (hm : covers 1 M) (b d x : ℝ)
    (hx : ∀ i, Measurable fun ω => X ω i) {p : Ω → Packet} (hp : AEMeasurable p μ) :
    AEMeasurable (fun ω => missedMass ha hm b d x (SplitExit.walk (X ω)) (p ω)) μ := by
  let q := hp.mk p
  have hq : Measurable q := hp.measurable_mk
  let E := {z : Packet × C(ℝ,ℝ) | incomplete b d x z.1 z.2}
  have he : MeasurableSet E := incomplete_meas b d x
  have hF : Measurable (fun y : Ω × C(ℝ,ℝ) => E.indicator (fun _ => (1:ℝ)) (q y.1,y.2)) :=
    (measurable_const.indicator he).comp ((hq.comp measurable_fst).prodMk measurable_snd)
  have H := path_expectation ha hm hx (fun ω g => E.indicator (fun _ => (1:ℝ)) (q ω,g)) hF
  refine H.aemeasurable.congr ?_
  filter_upwards [hp.ae_eq_mk] with ω hw
  rw [hw]
  exact integral_indicator_one (he.preimage
    (measurable_const.prodMk (actualPath_meas ha (SplitExit.walk (X ω)) hm)))

assert_kernel_only missedMass_meas
end TetraStereo.Engine.RingSaddle.Vary.Anchor
