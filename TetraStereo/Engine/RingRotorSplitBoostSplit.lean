import TetraStereo.Engine.RingRotorSplitBoostRead

/-! # Superposing the independent translation path onto the residual solution -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}

/-- The solution with all baseline data and no boost is driven only
by the residual noise. Uniqueness concerns nonnegative times. -/
structure System (C : Cluster I J) (F : Force I J) (x : Phase (I × J))
    (μ : Measure Ω) (B : ℝ → Ω → ℝ) (W : Ω → Bath I J)
    (Z : Ω → Orbit I J) (Y : ℝ → Ω → Orbit I J) : Prop where
  invariant : C.along F
  residual : ∀ᵐ ω ∂μ, Dynamics F x (W ω) (Z ω)
  meas : Measurable Z
  full : ∀ d, ∀ᵐ ω ∂μ,
    let P := Dynamics F (C.boost x d) (C.translateBath (W ω) (fun s => B s ω))
    P (Y d ω) ∧ ∀ y, P y → ∀ s ≥ 0, y s = Y d ω s
  observed : ∀ d, Measurable (Y d)

variable {C} {F : Force I J} {x : Phase (I × J)} {W : Ω → Bath I J}
    {Z : Ω → Orbit I J} {Y : ℝ → Ω → Orbit I J}
    (H : Wiener.Process μ ℱ B) (D : C.System F x μ B W Z Y) (ht : 0 ≤ t)
include H D ht

omit [Nonempty I] in
theorem delayed_sum (d : ℝ) :
    (fun ω => C.join (delayedPath B t (0,Real.sqrt C.M*d) ω,delay t (Z ω))) =ᵐ[μ]
      (delay t ∘ Y d) := by
  filter_upwards [D.residual,D.full d] with ω hr hb
  have hg := solution (0,Real.sqrt C.M*d) (H.continuous ω)
  have hp := hb.2 _ (C.superpose D.invariant hr hg)
  funext r
  exact hp _ (add_nonneg ht (le_max_right r 0))

omit [Nonempty I] in
theorem factor [IsProbabilityMeasure μ] (hi : IndepFun (history B) Z μ) (d : ℝ) :
    ((pathLaw μ B t (0,0+Real.sqrt C.M*d)).prod (μ.map (delay t ∘ Z))).map C.join =
      μ.map (delay t ∘ Y d) := by
  rw [zero_add]
  let y : Initial := (0,Real.sqrt C.M*d)
  have he : IndepFun (delayedPath B t y) (delay t ∘ Z) μ :=
    indep_of_indep_of_le_left (hi.comp measurable_id (delay_meas t))
      (path_from_history H ht y).comap_le
  have hg := delayedPath_meas H ht y
  have hz := (delay_meas t).comp D.meas
  have h := (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hz.aemeasurable).mp he
  rw [pathLaw,← h,Measure.map_map C.join_meas (hg.prodMk hz)]
  exact Measure.map_congr (delayed_sum H D ht d)

assert_kernel_only delayed_sum
assert_kernel_only factor

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
