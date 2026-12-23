import TetraStereo.Engine.RingRotorSplitExistIncrement

/-! # Independence of unrestricted past coordinates from a future increment -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

variable {ν : Measure (ℚ → ℝ)} [IsProbabilityMeasure ν] {B : ℝ → (ℚ → ℝ) → ℝ}

theorem Skeleton.past (H : Skeleton ν)
    (hm : ∀ t, Measurable (B t))
    (ht : ∀ᵐ ω ∂ν, ∀ r : ℝ, Tendsto (fun n => ω (grid n r)) atTop (𝓝 (B r ω)))
    {s t : ℝ} (hst : s ≤ t) :
    IndepFun (fun ω (r : Set.Iic s) => B r.val ω) (fun ω => B t ω-B s ω) ν := by
  refine IndepFun.process_indepFun (X := fun r : Set.Iic s => B r.val)
    (fun _ => hm _) ((hm t).sub (hm s)).aemeasurable fun I => ?_
  let X := fun (n : ℕ) (ω : ℚ → ℝ) (r : I) => ω (grid n r.val.val)
  let Y := fun (n : ℕ) (ω : ℚ → ℝ) => ω (grid n t)-ω (grid n s)
  have hi (n : ℕ) : IndepFun (X n) (Y n) ν := by
    let time : I → Set.Iic (grid n s) :=
      fun r => ⟨grid n r.val.val,grid_mono n r.val.property⟩
    have hp := H.independent _ _ (grid_nonneg n s) (grid_mono n hst)
    exact hp.comp (measurable_pi_lambda (fun ω r => ω (time r))
      (fun r => measurable_pi_apply _)) measurable_id
  refine independent_limit (fun n => measurable_pi_lambda _ fun r => measurable_pi_apply _)
    (fun n => (measurable_pi_apply (grid n t)).sub (measurable_pi_apply (grid n s)))
    (measurable_pi_lambda _ fun i => hm _) ((hm t).sub (hm s)) hi ?_ ?_
  · filter_upwards [ht] with ω hω using tendsto_pi_nhds.mpr fun r => hω _
  filter_upwards [ht] with ω hω using (hω t).sub (hω s)

assert_kernel_only Skeleton.past
end TetraStereo.Engine.RingSaddle.Wiener.Construction
