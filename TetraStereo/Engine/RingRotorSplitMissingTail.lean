import TetraStereo.Engine.RingRotorSplitMissingFresh

/-!
# Independence of the post-delay forcing

The future path is represented by all its coordinates, with time measured
from the delay and clamped to zero on negative arguments. The measurable
space is the product sigma field. Every path used by the model is continuous.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing

open Wiener Filter Topology Real Set
namespace OU
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}

theorem memory_meas (W : Ω → ℝ → ℝ) (hw : ∀ ω, Continuous (W ω))
    (hz : ∀ ω, W ω 0 = 0) (hm : ∀ s ≥ 0, Measurable fun ω => W ω s) (ht : 0 ≤ t) :
    Measurable (fun ω => memory (W ω) t) := by
  have hl : Tendsto (fun n ω => sumNoise exp (W ω) t n (n+1)) atTop
      (𝓝 (fun ω => integrate exp exp (W ω) t)) :=
    tendsto_pi_nhds.mpr fun ω => sumNoise_limit ht Real.hasDerivAt_exp
      Real.continuous_exp (hw ω) (hz ω)
  have he : Measurable (fun ω => integrate exp exp (W ω) t) := by
    apply measurable_of_tendsto_metrizable _ hl
    intro n
    unfold sumNoise
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((hm _ (tick_nonneg ht n (i+1))).sub (hm _ (tick_nonneg ht n i))).const_mul _
  have hid : (fun ω => memory (W ω) t) =
      fun ω => exp (-t) * (exp t * W ω t - integrate exp exp (W ω) t) := by
    funext ω
    rw [integrate,sub_sub_cancel,memory]
  rw [hid]
  exact (((hm t ht).const_mul _).sub he).const_mul _

abbrev Path := ℝ → Initial

def forcing (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) (r : ℝ) :=
  flow (0,0) (futureNoise (fun s => B s ω) t) (max r 0)

theorem forcing_post (H : Process μ ℱ B) (t : ℝ) :
    Measurable[MeasurableSpace.comap (fresh B t) inferInstance] (forcing B t) := by
  let W := fun ω => futureNoise (fun s => B s ω) t
  have hc (ω : Ω) : Continuous (W ω) := by
    have := H.continuous ω
    exact (this.comp (continuous_const.add continuous_id)).sub continuous_const
  have hz (ω : Ω) : W ω 0 = 0 := by simp [W,futureNoise]
  letI : MeasurableSpace Ω := MeasurableSpace.comap (fresh B t) inferInstance
  have hm (s : ℝ) (hs : 0 ≤ s) : Measurable (fun ω => W ω s) := by
    have he : Measurable fun ω => fresh B t ω s :=
      (measurable_pi_apply _).comp (comap_measurable (fresh B t))
    simpa only [fresh,max_eq_left hs,W,futureNoise] using he
  apply measurable_pi_lambda
  intro r
  have hw := hm (max r 0) (le_max_right _ _)
  have hi := memory_meas W hc hz hm (le_max_right r 0)
  exact (measurable_const.add hi).prodMk ((measurable_const.add hw).sub hi)

theorem forcing_meas (H : Process μ ℱ B) (ht : 0 ≤ t) :
    Measurable (forcing B t) :=
  (forcing_post H _).mono (fresh_meas H ht).comap_le le_rfl

theorem forcing_independent [IsProbabilityMeasure μ] (H : Process μ ℱ B) (ht : 0 ≤ t)
    {A : Type*} [MeasurableSpace A] {X : Ω → A} (hx : Measurable[ℱ t] X) :
    IndepFun X (forcing B t) μ :=
  indep_of_indep_of_le_right (fresh_independent H ht hx) (forcing_post H t).comap_le

def continuePath (p : (ℝ × ℝ) × Path) (r : ℝ) : Initial :=
  (p.1.2 + p.1.1*(1-exp (-(max r 0))) + (p.2 r).1, exp (-(max r 0))*p.1.1 + (p.2 r).2)

@[fun_prop] theorem continuePath_meas : Measurable continuePath := by
  unfold continuePath
  fun_prop

def delayedPath (B : ℝ → Ω → ℝ) (t : ℝ) (x : Initial) (ω : Ω) (r : ℝ) :=
  endpoint B x (t+max r 0) ω

theorem delayedPath_cont (H : Process μ ℱ B) (x : Initial) (t : ℝ) (ω : Ω) :
    Continuous (delayedPath B t x ω) :=
  (solution x (H.continuous ω)).cont.comp (continuous_const.add (continuous_id.max continuous_const))

theorem delayedPath_meas (H : Process μ ℱ B) (ht : 0 ≤ t) (x : Initial) :
    Measurable (delayedPath B t x) :=
  measurable_pi_lambda _ fun r =>
    (endpoint_known H (add_nonneg ht (le_max_right r 0)) _).mono (ℱ.le _) le_rfl

theorem continuePath_eq (H : Process μ ℱ B) (ht : 0 ≤ t) (x : Initial) (ω : Ω) :
    continuePath ((endpoint B x t ω).swap, forcing B t ω) = delayedPath B t x ω := by
  funext r
  rw [delayedPath,endpoint,endpoint,flow_restart (H.continuous ω) x ht (le_max_right r 0)]
  simp only [continuePath, Prod.swap, forcing, flow]
  ext <;> ring

assert_kernel_only forcing_independent
assert_kernel_only delayedPath_cont
assert_kernel_only continuePath_eq
end OU
end TetraStereo.Engine.RingSaddle.Missing
