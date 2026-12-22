import TetraStereo.Engine.RingRotorSplitMissingModel

/-!
# Simulating the exact delayed observation from a visible numerical record

Read the pre-thermostat position on the common almost-sure set for all
launches. Subtract it from the first saved position and rescale. The
resulting pair needs only one independent standard normal to produce the
entire exact transition when the first drift equals the free shear.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing
open Launch Sampled Split GaussianBound

variable {S : Schedule Unit} {t : ℝ}

def theta (S : Schedule Unit) (x : Initial) := x.1 + S.a 0 * x.2

def pair (S : Schedule Unit) (t : ℝ) (x : Initial) :=
  (channel (vGain t) x.2).map fun z => (z, theta S x)

instance pair_prob (S : Schedule Unit) (t : ℝ) (x : Initial) :
    IsProbabilityMeasure (pair S t x) :=
  Measure.isProbabilityMeasure_map (μ := channel (vGain t) x.2) (by fun_prop)

theorem channel_shift (m d : ℝ) :
    normal.map (fun w : ℝ => m*d + w) = channel m d := by
  rw [normal, gaussianReal_map_const_add, zero_add]
  rfl

theorem Matched.read_pair (h : Matched S t) (hv : S.visible ()) :
    Dom (record S) (pair S t) := by
  obtain ⟨D,hD,ha⟩ := S.universal_decoder h.reg
  let r : Output → ℝ := fun q => D q ⟨(),hv⟩
  have hr : Measurable r := (measurable_pi_apply _).comp hD
  let f : Output → ℝ × ℝ := fun q => ((q 0 () - r q) / (S.b 0 * noiseV t), r q)
  have hf : Measurable f := by unfold f; fun_prop
  apply Dom.map hf
  intro x
  have he : (white (Unit × ℕ)).map (fun w => w ((),0)) = normal :=
    Measure.infinitePi_map_eval (fun _ : Unit × ℕ => normal) ((),0)
  rw [record, Schedule.law, Measure.map_map hf (S.measurable_positions _ h.reg),
    pair, ← channel_shift, ← he,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [ha] with w hw
  have hθ : r (S.positions (state x) w) = theta S x := by
    simp only [r, hw, Schedule.kept, Schedule.speed, state, h.free, add_zero, theta]
  simp only [Function.comp_apply, f, hθ, Prod.mk.injEq, and_true]
  simp only [Schedule.positions, Schedule.orbit, Schedule.step, Schedule.speed, state, h.free,
    h.decay, h.noise, theta, vGain]
  have hp := h.drift
  have hσ := h.hv
  field_simp
  ring

theorem Dom.augment {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : Initial → Measure A) [∀ x, IsProbabilityMeasure (P x)] (μ : Measure B) [IsProbabilityMeasure μ] :
    Dom P (fun x => (P x).prod μ) := by
  refine ⟨Kernel.id ×ₖ Kernel.const A μ, inferInstance, fun x => ?_⟩
  rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]

def assemble (t : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (noiseV t*p.1.1,p.1.2 + noiseQ t*p.2 + shear t*(noiseV t*p.1.1))

theorem Matched.add_bridge (h : Matched S t) (hc : S.a 0 = shear t) :
    Dom (pair S t) (phase t) := by
  apply (Dom.augment (pair S t) normal).trans
  apply Dom.map (f := assemble t) (by unfold assemble; fun_prop)
  intro x
  have hq := h.hq
  have hl := Measure.map_prod_map (channel (vGain t) x.2) normal
    (show Measurable (fun z : ℝ => (z, theta S x)) by fun_prop) measurable_id
  have hr := Measure.map_prod_map (channel (vGain t) x.2) normal measurable_id
    (show Measurable (fun z : ℝ => qGain t*x.2 + z) by fun_prop)
  rw [Measure.map_id] at hl
  rw [Measure.map_id, channel_shift] at hr
  rw [pair,hl,phase,delayed,hr,Measure.map_map (by unfold assemble; fun_prop) (by fun_prop),
    Measure.map_map (by unfold restorePhase; fun_prop) (by fun_prop)]
  congr 1
  funext p
  apply Prod.ext
  · rfl
  · simp only [Function.comp_apply,Prod.map,assemble,restorePhase,id,theta,hc,qGain]
    field_simp
    ring

theorem Matched.sufficient (h : Matched S t) (hc : S.a 0 = shear t) (hv : S.visible ()) :
    Dom (record S) (phase t) :=
  (h.read_pair hv).trans (h.add_bridge hc)

assert_kernel_only Matched.read_pair
assert_kernel_only Matched.add_bridge
assert_kernel_only Matched.sufficient
end TetraStereo.Engine.RingSaddle.Missing
