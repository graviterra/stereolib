import TetraStereo.Engine.RingRotorSplitBiasNewSaturation

/-! # Convergent products over every turn of the positive-drift path -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x y : ℝ} {ω : BrownianPath}

theorem Process.full_list (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, ∀ᶠ n in atTop,
      location atTime (horizon n) ω = horizon n - shortfall ω ∧
      Turns.Valid (horizon n) (ranges atTime (horizon n) ω) ∧
      Summable (fun i => (ranges atTime (horizon n) ω i)^2) ∧
      range (ranges atTime (horizon n) ω) = switches ω := by
  filter_upwards [P.saturates hx,
      ae_all_iff.mpr (fun n => P.drift_square x (horizon_pos n)),
      ae_all_iff.mpr (fun n => P.drift_enumeration x (horizon_pos n)),
      ae_all_iff.mpr (fun n => P.drift_valid x (horizon_pos n))]
    with ω hs hi he hv
  obtain ⟨K,_,h⟩ := hs
  filter_upwards [horizon_limit.eventually (eventually_ge_atTop K)] with n hn
  obtain ⟨hh,hv',ht⟩ := h _ hn
  exact ⟨hv'.trans ht,hv n,hi n,(he n).trans hh⟩

theorem Process.full_square (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, Summable (fun r : switches ω => (r : ℝ)^2) := by
  filter_upwards [P.full_list hx] with ω hw
  obtain ⟨n,_,hv,hs,he⟩ := hw.exists
  rw [← he,← (Equiv.ofInjective _ hv.ordered.injective).summable_iff]
  exact hs

def switchLap (ω : BrownianPath) (x : ℝ) :=
  lap (modes (fun r : switches ω => (r : ℝ))) (x^2/2)

theorem switchLap_pos (ω : BrownianPath) (x : ℝ) : 0 < switchLap ω x := exp_pos _

theorem switch_product (hs : Summable (fun r : switches ω => (r : ℝ)^2)) (hx : 0 < x) :
    HasProd (fun r : switches ω => rangeFactor x r) (switchLap ω x) := by
  have hp := lap_hasProd hs (show 0 < x^2/2 by positivity)
  rw [show 2*(x^2/2) = x^2 by ring,sqrt_sq hx.le] at hp
  exact hp

theorem switch_quotient (hs : Summable (fun r : switches ω => (r : ℝ)^2))
    (hx : 0 < x) (hy : 0 < y) :
    HasProd (fun r : switches ω => rangeFactor y r / rangeFactor x r)
      (switchLap ω y / switchLap ω x) := by
  have hp := switch_product hs hx
  have hq := switch_product hs hy
  unfold HasProd at *
  simpa only [Finset.prod_div_distrib] using hq.div hp (switchLap_pos ω x).ne'

theorem Process.saturated_scale (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, ∀ᶠ n in atTop, ∀ y > 0,
      scaled (horizon n) y ω =
        2*horizon n * exp (-y*shortfall ω) * switchLap ω y / edge y (horizon n) := by
  filter_upwards [P.full_list hx,P.full_square hx] with ω hw hs
  filter_upwards [hw] with n hn
  obtain ⟨hl,hv,hi,he⟩ := hn
  intro y hy
  have hh := (switch_product hs hy).tprod_eq
  rw [scaled,likelihoodScale,hl,show y*(horizon n - shortfall ω - horizon n) =
    -y*shortfall ω by ring]
  rw [lap_rates hi (by positivity) 0,show 2*(y^2/2) = y^2 by ring,sqrt_sq hy.le,
    rangeFactor_zero,one_mul,← hh,← he,tprod_range _ hv.ordered.injective]

assert_kernel_only Process.full_square
assert_kernel_only switch_quotient
assert_kernel_only Process.saturated_scale
end TetraStereo.Engine.RingSaddle.Wiener
