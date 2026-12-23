import TetraStereo.Engine.RingRotorSplitMatrixBinLaw

/-! # A measurable conditional law on the countable dense panel -/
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

local instance binDenseSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance binDenseBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

include hm in
theorem horizon_panel_meas (s : ι → ℝ) :
    Measurable (fun ω => ((horizon ha (S ω) hn).panel s : Measure (ι → ℝ))) := by
  refine gaussian_measurable (fun ω => (horizon ha (S ω) hn).gaussian s)
    (fun ω i => (horizon ha (S ω) hn).corr_self _) ?_
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  have he (t : ℝ) : Measurable (fun ω => energy (tail ha (S ω) 0 N) t) :=
    (tail_eval ha hm N (measurable_const (a := exp (-2*t)))).log.div_const 2
  simp only [Horizon.corr,Horizon.height,horizon_info,Spectral.mix]
  have hi := he (s i)
  have hj := he (s j)
  fun_prop

open TopologicalSpace

def densePanel (ha : 0 < a) (S : ℕ → ℝ) (N : Option ℕ) (w : Bath) (i : ℕ) :=
  trajectory ha S N (denseSeq ℝ i) w

include hn in
theorem densePanel_meas (Y : ℕ → ℝ) : Measurable (densePanel ha Y N) :=
  measurable_pi_lambda _ fun i => (actual ha Y hn).measurable_Z (denseSeq ℝ i)

include hm hn in
theorem conditional_dense :
    Measurable (fun ω => (source N).map (densePanel ha (S ω) N)) := by
  haveI (ω : Ω) : IsProbabilityMeasure ((source N).map (densePanel ha (S ω) N)) :=
    Measure.isProbabilityMeasure_map (densePanel_meas ha hn (S ω)).aemeasurable
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro B hB
  obtain ⟨I,A,hA,rfl⟩ := (mem_measurableCylinders _).mp hB
  let s := fun i : I => denseSeq ℝ i.val
  have hr : Measurable (I.restrict : (ℕ → ℝ) → I → ℝ) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have he (ω : Ω) : (source N).map (densePanel ha (S ω) N) (cylinder I A) =
      ((horizon ha (S ω) hn).panel s : Measure (I → ℝ)) A := by
    rw [← actual_panel,cylinder,Measure.map_apply (densePanel_meas ha hn (S ω)) (hr hA),
      Measure.map_apply (measurable_pi_lambda _ fun _ => (actual ha (S ω) hn).measurable_Z _) hA]
    rfl
  simp only [he]
  exact (Measure.measurable_coe hA).comp (horizon_panel_meas ha hn hm s)

assert_kernel_only conditional_dense
end TetraStereo.Engine.RingSaddle.Vary.Anchor
