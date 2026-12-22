import TetraStereo.Engine.RingRotorSplitBoostSplit

/-! # An interacting molecule with a common boost and an independent translation bath -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}

variable {C} {F : Force I J} {x : Phase (I × J)} {W : Ω → Bath I J}
    {Z : Ω → Orbit I J} {Y : ℝ → Ω → Orbit I J}

variable (H : Wiener.Process μ ℱ B) (D : C.System F x μ B W Z Y)
include H D

theorem exact_erased (ht : 0 ≤ t) (d : ℝ) :
    μ.map (fun ω r => C.relative ((delay t (Y d ω) r).1)) =
      μ.map (fun ω r => C.relative ((delay t (Y 0 ω) r).1)) := by
  have he (b : ℝ) :
      μ.map (fun ω r => C.relative ((delay t (Y b ω) r).1)) =
      μ.map (fun ω r => C.relative ((delay t (Z ω) r).1)) := by
    apply Measure.map_congr
    filter_upwards [delayed_sum H D ht b] with ω hω
    funext r
    rw [← show _ = delay t (Y b ω) from hω]
    exact C.centered _ _
  exact (he d).trans (he 0).symm

/-- The simulation never needs to invert a molecular trajectory. Strictness
uses the impossibility of simulating the scalar BAOAB observation from
the more informative pair of input paths. -/
theorem common [IsProbabilityMeasure μ] {S : Schedule (I × J)}
    (ha : C.Midpoint S t) (hi : IndepFun (history B) Z μ) :
    Launch.dominates (C.firstLaw S x) (fun d => μ.map (delay t ∘ Y d)) ∧
    ¬ Launch.dominates (fun d => μ.map (delay t ∘ Y d)) (C.firstLaw S x) := by
  haveI : IsProbabilityMeasure (μ.map (delay t ∘ Z)) :=
    Measure.isProbabilityMeasure_map ((delay_meas t).comp D.meas).aemeasurable
  exact strict H ha.time 0 0 _ (Real.sqrt_pos.mpr C.Mpos).ne' _ _
    _ (C.measurable_offset S t x) (C.adjusted ha x) _
    _ C.join_meas (factor H D ha.time.le hi)

assert_kernel_only exact_erased
assert_kernel_only common

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
