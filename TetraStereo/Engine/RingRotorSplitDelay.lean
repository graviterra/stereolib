import TetraStereo.Engine.RingRotorSplitCompact
import TetraStereo.Engine.RingRotorSplitAdvantage

/-! # A single numerical position strictly dominates a delayed free phase
Both observations here use the physical velocity parameter, with initial
position known. Every parameter-independent Markov continuation has the
same comparison. The two independent Gaussian coordinates of the exact
transition are the starting point, as specified in the paper.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Sampled
open Launch MeasureTheory ProbabilityTheory
open scoped NNReal

def channel (c d : ℝ) := gaussianReal (c*d) 1

instance prob_channel (c d : ℝ) : IsProbabilityMeasure (channel c d) := by
  unfold channel
  infer_instance

theorem scalar (c : ℝ) : GaussianExperiment (channel c) (fun y => c*y) (c^2) := by
  refine ⟨sq_nonneg _, by fun_prop, fun d => ?_, fun d => ?_⟩
  · have he := gaussian_shift (c*d)
    unfold normal at he
    rw [gaussianReal_map_const_add, zero_add] at he
    rw [channel, channel, mul_zero, he]
    congr 1
    funext y
    unfold tilt
    congr 2
    ring
  · rw [channel, gaussianReal_map_const_mul, ← mul_assoc, ← sq, mul_one]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    rfl

def noiseV (t : ℝ) := Real.sqrt ((1-Real.exp (-t)^2)/2)
def noiseQ (t : ℝ) := Real.sqrt (t-2*shear t)
def midGain (t : ℝ) := (1+Real.exp (-t))/noiseV t
def vGain (t : ℝ) := Real.exp (-t)/noiseV t
def qGain (t : ℝ) := shear t/noiseQ t

def single (q t d : ℝ) : Measure ℝ :=
  (channel (midGain t) d).map (fun y => q+t/2*noiseV t*y)

def restorePhase (q t : ℝ) (y : ℝ × ℝ) :=
  (noiseV t*y.1, q+noiseQ t*y.2 + shear t * (noiseV t*y.1))

def delayed (q t d : ℝ) : Measure (ℝ × ℝ) :=
  ((channel (vGain t) d).prod (channel (qGain t) d)).map (restorePhase q t)

variable {t : ℝ} (q : ℝ)

theorem single_experiment (ht : 0 < t) :
    ∃ s, GaussianExperiment (single q t) s ((1+Real.exp (-t))^2 / ((1-Real.exp (-t)^2)/2)) := by
  have h := (scalar (midGain t)).transfer (F := fun y => q+t/2*noiseV t*y)
    (S := fun y => midGain t*((y-q)/(t/2*noiseV t))) (by fun_prop) (by fun_prop) (by
      intro y
      have hp : 0 < noiseV t := Real.sqrt_pos.mpr (velocity_variance_pos ht)
      dsimp only
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)])
  have he : midGain t ^ 2 = (1+Real.exp (-t))^2 / ((1-Real.exp (-t)^2)/2) := by
    rw [midGain, div_pow, noiseV, Real.sq_sqrt (velocity_variance_pos ht).le]
  rw [he] at h
  exact ⟨_,h⟩


theorem delayed_experiment (ht : 0 < t) :
    ∃ s, GaussianExperiment (delayed q t) s (stepCost t 1 0) := by
  have hv : 0 < noiseV t := Real.sqrt_pos.mpr (velocity_variance_pos ht)
  have hq : 0 < noiseQ t := Real.sqrt_pos.mpr (bridge_variance_pos ht)
  have h := ((scalar (vGain t)).independent (scalar (qGain t))).transfer
    (F := restorePhase q t)
    (S := fun y => vGain t*(y.1/noiseV t) + qGain t*((y.2-shear t*y.1-q)/noiseQ t))
    (by unfold restorePhase; fun_prop) (by fun_prop) (by
      intro y
      simp only [restorePhase, add_sub_cancel_right, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hv.ne', mul_div_cancel_left₀ _ hq.ne'])
  have he : vGain t ^ 2 + qGain t ^ 2 = stepCost t 1 0 := by
    rw [vGain, qGain, div_pow, div_pow, noiseV, noiseQ,
      Real.sq_sqrt (velocity_variance_pos ht).le, Real.sq_sqrt (bridge_variance_pos ht).le]
    simp [stepCost]
  rw [he] at h
  exact ⟨_,h⟩

theorem strict_advantage (ht : 0 < t) :
    dominates (single q t) (delayed q t) ∧ ¬ dominates (delayed q t) (single q t) := by
  obtain ⟨s,h⟩ := single_experiment q ht
  obtain ⟨k,g⟩ := delayed_experiment q ht
  haveI (d : ℝ) : IsProbabilityMeasure (single q t d) :=
    Measure.isProbabilityMeasure_map (μ := channel (midGain t) d) (by fun_prop)
  haveI (d : ℝ) : IsProbabilityMeasure (delayed q t d) :=
    Measure.isProbabilityMeasure_map (μ := (channel (vGain t) d).prod (channel (qGain t) d))
      (by unfold restorePhase; fun_prop)
  exact ⟨(h.dominates_iff g).mpr (phase_lt_one_position ht).le,
    fun hr => (not_le_of_gt (phase_lt_one_position ht)) ((g.dominates_iff h).mp hr)⟩

theorem strict_future {A : Type} [MeasurableSpace A] (ht : 0 < t)
    (K : Kernel (ℝ × ℝ) A) [IsMarkovKernel K] :
    let F := fun d => K ∘ₘ delayed q t d
    dominates (single q t) F ∧ ¬ dominates F (single q t) := by
  obtain ⟨h,g⟩ := strict_advantage q ht
  have hk : dominates (delayed q t) (fun d => K ∘ₘ delayed q t d) :=
    ⟨K,inferInstance,fun _ => rfl⟩
  exact ⟨h.trans hk,fun hx => g (hk.trans hx)⟩

end TetraStereo.Engine.RingSaddle.Sampled
