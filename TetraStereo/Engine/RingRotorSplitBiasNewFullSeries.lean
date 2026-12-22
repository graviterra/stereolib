import TetraStereo.Engine.RingRotorSplitBiasNewMeanCount

/-! # A measurable enumeration for integrating over the actual set of turns -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

def allTurn (j : ℕ) (ω : BrownianPath) :=
  limsup (fun n => ranges atTime (horizon n) ω j) atTop

theorem Process.allTurn_meas (P : Process μ ℱ B) (j : ℕ) :
    Measurable (allTurn j) :=
  Measurable.limsup (f := fun n ω => ranges atTime (horizon n) ω j) fun n =>
    (measurable_pi_apply _).comp
      ((P.canonical.restart (horizon_pos n)).meas.mono (P.canonical.history_sub _) le_rfl)

theorem Process.allTurn_list (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, Function.Injective (fun j => allTurn j ω) ∧
      range (fun j => allTurn j ω) = switches ω := by
  filter_upwards [P.full_list hx] with ω hw
  obtain ⟨n,_,hv,_,he⟩ := hw.exists
  have hf : (fun j => allTurn j ω) = ranges atTime (horizon n) ω := by
    funext j
    apply Tendsto.limsup_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with m hm
    have h : ranges atTime (horizon n) ω = ranges atTime (horizon m) ω :=
      (hv.ordered.dual_right.range_inj hm.2.1.ordered.dual_right).mp
        (he.trans hm.2.2.2.symm)
    exact congrFun h j
  rw [hf]
  exact ⟨hv.ordered.injective,he⟩

def Process.turnMeasure (P : Process μ ℱ B) (x : ℝ) : Measure ℝ :=
  Measure.sum (fun n => (P.law x).map (allTurn n))

theorem Process.turnMeasure_sum (P : Process μ ℱ B) (hx : 0 < x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂P.turnMeasure x) = ∫⁻ ω, ∑' r : switches ω, f r ∂P.law x := by
  rw [turnMeasure,lintegral_sum_measure]
  simp_rw [lintegral_map hf (P.allTurn_meas _)]
  have hm (i : ℕ) : AEMeasurable (fun ω => f (allTurn i ω)) (P.law x) :=
    (hf.comp (P.allTurn_meas i)).aemeasurable
  rw [← lintegral_tsum hm]
  apply lintegral_congr_ae
  filter_upwards [P.allTurn_list hx] with ω hw
  rw [← hw.2,tsum_range _ hw.1]

assert_kernel_only Process.turnMeasure_sum
end TetraStereo.Engine.RingSaddle.Wiener
