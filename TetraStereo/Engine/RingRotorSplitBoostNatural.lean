import TetraStereo.Engine.RingRotorSplitBoostIncrements

/-! # The projected Gaussian coordinate has its own Brownian filtration -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Launch Missing Missing.OU Split

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ}

namespace Brownian
variable (H : Brownian μ B)
include H

theorem past {s t : ℝ} (hst : s ≤ t) :
    IndepFun (fun ω (r : Set.Iic s) => B r ω) (B t - B s) μ := by
  let X := fun r : Set.Iic s => B r
  let Y := fun _ : Unit => B t - B s
  have g : IsGaussianProcess (Sum.elim X Y) μ := by
    apply H.gaussian.of_isGaussianProcess
    rintro (r|_)
    · exact ⟨{r.val},.proj ⟨r.val,by simp⟩,fun _ => rfl⟩
    · exact ⟨{t,s},(.proj ⟨t,by simp⟩) - (.proj ⟨s,by simp⟩),fun _ => rfl⟩
  have he : ∀ i j, covariance (X i) (Y j) μ = 0 := by
    intro r _
    have h : (r:ℝ) ≤ s := r.2
    change covariance (B r) (B t - B s) μ = 0
    rw [covariance_sub_right (H.lp _) (H.lp t) (H.lp s),H.cov,H.cov,clock,clock,
      min_eq_left (max_le_max (h.trans hst) le_rfl),min_eq_left (max_le_max h le_rfl),sub_self]
  have hp := uncorrelated g (fun r => H.meas r) (fun _ => (H.meas t).sub (H.meas s)) he
  exact hp.comp measurable_id (measurable_pi_apply ())

def nat (H : Brownian μ B) := Filtration.natural B (fun t => (H.meas t).stronglyMeasurable)

theorem process : Wiener.Process μ H.nat B := by
  refine ⟨H.zero,fun t _ => ?_,H.continuous,fun _ _ => H.increments,?_⟩
  · exact (comap_measurable (B t)).mono (le_iSup₂_of_le t le_rfl le_rfl) le_rfl
  intro s t _ hst Y hy
  refine indep_of_indep_of_le_left (H.past hst) (hy.comap_le.trans ?_)
  let V := fun ω (r : Set.Iic s) => B r ω
  apply iSup₂_le
  intro r hr
  exact ((measurable_pi_apply (⟨r,hr⟩ : Set.Iic s)).comp (comap_measurable V)).comap_le

assert_kernel_only past
assert_kernel_only process
end Brownian

end TetraStereo.Engine.RingSaddle.Boost
