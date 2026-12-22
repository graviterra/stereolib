import TetraStereo.Engine.RingRotorSplitBoostTransverse

/-! # A common boost in an interacting molecule with an isotropic Brownian bath -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ → Ω → I × J → ℝ} {S : Schedule (I × J)} {t : ℝ}
    {F : Force I J} {x : Phase (I × J)} {Y : ℝ → Ω → Orbit I J}

/-- The force is invariant along the boost direction. The residual solution
is a measurable function of its driving bath. The full dynamics have
a unique measurable solution, almost surely for each fixed launch. -/
structure Solutions (C : Cluster I J) (F : Force I J) (x : Phase (I × J))
    (μ : Measure Ω) (W : ℝ → Ω → I × J → ℝ) (Y : ℝ → Ω → Orbit I J) : Prop where
  along : C.along F
  residual : ∃ f : Bath I J → Orbit I J, Measurable f ∧
    ∀ᵐ ω ∂μ, Dynamics F x (transverse C.axis W ω) (f (transverse C.axis W ω))
  full : ∀ d, ∀ᵐ ω ∂μ,
    let P := Dynamics F (C.boost x d) (fun s => W s ω)
    P (Y d ω) ∧ ∀ y, P y → ∀ s ≥ 0, y s = Y d ω s
  observed : ∀ d, Measurable (Y d)

/-- One center-of-mass position strictly dominates the exact delayed phase
trajectory. Centering removes the boost from both laws, even at all times.
Neither force balance nor a linear interaction is assumed. -/
theorem molecule (H : Isotropic μ W) (D : C.Solutions F x μ W Y)
    (ha : C.Midpoint S t) (hi : C.Invariant S) :
    (Launch.dominates (C.firstLaw S x) (fun d => μ.map (delay t ∘ Y d)) ∧
    ¬ Launch.dominates (fun d => μ.map (delay t ∘ Y d)) (C.firstLaw S x)) ∧
    (∀ d, μ.map (fun ω r => C.relative ((delay 0 (Y d ω) r).1)) =
      μ.map (fun ω r => C.relative ((delay 0 (Y 0 ω) r).1))) ∧
    (∀ d, (S.law (C.boost x d)).map (fun r n => C.relative (r n)) =
      (S.law x).map (fun r n => C.relative (r n))) := by
  let B := longitudinal C.axis W
  let T := transverse C.axis W
  have hb := H.longitudinal_brownian C.unit_axis
  have ht : Measurable T := measurable_pi_lambda _ fun s => measurable_pi_lambda _ fun p =>
    ((measurable_pi_apply p).comp (H.meas s)).sub ((hb.meas s).const_mul _)
  have he (ω : Ω) : C.translateBath (T ω) (fun s => B s ω) = (fun s => W s ω) := by
    funext s p
    exact sub_add_cancel _ _
  obtain ⟨f,hf,hr⟩ := D.residual
  have hD : C.System F x μ B T (f ∘ T) Y := by
    refine ⟨D.along,hr,hf.comp ht,fun d => ?_,D.observed⟩
    simp_rw [he]
    exact D.full d
  exact ⟨common hb.process hD ha ((H.independent C.unit_axis).comp measurable_id hf),
    exact_erased hb.process hD le_rfl,numerical_erased hi ha.regular x⟩

assert_kernel_only molecule

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
