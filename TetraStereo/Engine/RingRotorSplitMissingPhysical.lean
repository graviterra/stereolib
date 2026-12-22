import TetraStereo.Engine.RingRotorSplitMissingPair
import TetraStereo.Engine.RingRotorSplitMissingFuture

/-! # Exact first position and kinetic transition in physical units -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing
open Launch Sampled Split GaussianBound

variable {S : Schedule Unit} {t : ℝ}

theorem Matched.first_frame (h : Matched S t) (ha : S.a 0 = S.b 0) (x : Initial) :
    (record S x).map (fun q => q 0 ()) = single x.1 t x.2 := by
  have he : (white (Unit × ℕ)).map (fun w => w ((),0)) = normal :=
    Measure.infinitePi_map_eval (fun _ : Unit × ℕ => normal) ((),0)
  rw [record,Schedule.law,Measure.map_map (by fun_prop) (S.measurable_positions _ h.reg),
    single, ← channel_shift, ← he, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext w
  have hσ := h.hv
  have hb : S.b 0 = t/2 := by linarith [h.split]
  simp only [Function.comp_apply, Schedule.positions, Schedule.orbit, Schedule.step,
    Schedule.speed, state, h.free, h.decay, h.noise, midGain, ha, hb]
  field_simp
  ring

theorem known_position (h : Matched S t) (ha : S.a 0 = S.b 0)
    {A : Type} [MeasurableSpace A] (K : Kernel (ℝ × ℝ) A) [IsMarkovKernel K] (q : ℝ) :
    let P := fun d => (record S (q,d)).map (fun r => r 0 ())
    let Q := fun d => future t K (q,d)
    dominates P Q ∧ ¬ dominates Q P := by
  dsimp only
  simp_rw [h.first_frame ha]
  exact known K q h.time

theorem unscale {c s a : ℝ} (hs : 0 < s) (h : c^2 = s) (hc : 0 < c) (v : ℝ) :
    (channel (a/c) v).map (c * ·) = gaussianReal (a*v) s.toNNReal := by
  rw [channel, gaussianReal_map_const_mul, mul_one,
    show c*(a/c*v) = a*v by field_simp]
  congr 1
  apply NNReal.eq
  exact h.trans (Real.coe_toNNReal _ hs.le).symm

theorem phase_kinetic (ht : 0 < t) (x : Initial) :
    (phase t x).map Prod.swap = kinetic t x := by
  let f := fun z : ℝ => x.1 + noiseQ t * z
  let g := fun z : ℝ => noiseV t * z
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hv := velocity_variance_pos ht
  have hq := bridge_variance_pos ht
  have ha : (channel (vGain t) x.2).map g =
      gaussianReal (Real.exp (-t)*x.2) ((1-Real.exp (-t)^2)/2).toNNReal :=
    unscale hv (Real.sq_sqrt hv.le) (Real.sqrt_pos.mpr hv) _
  have hb : (channel (qGain t) x.2).map f =
      gaussianReal (x.1+shear t*x.2) (t-2*shear t).toNNReal := by
    change (channel (qGain t) x.2).map ((x.1 + ·) ∘ (noiseQ t * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      qGain, noiseQ, unscale hq (Real.sq_sqrt hq.le) (Real.sqrt_pos.mpr hq) _,
      gaussianReal_map_const_add, add_comm]
  rw [phase,delayed,Measure.map_map measurable_swap
    (by unfold restorePhase; fun_prop),kinetic_apply,← ha,← hb,
    Measure.map_prod_map _ _ hf hg,← Measure.prod_swap (μ := channel (vGain t) x.2)
      (ν := channel (qGain t) x.2), Measure.map_map (hf.prodMap hg) measurable_swap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

assert_kernel_only Matched.first_frame
assert_kernel_only known_position
assert_kernel_only phase_kinetic
end TetraStereo.Engine.RingSaddle.Missing
