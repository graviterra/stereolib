import TetraStereo.Engine.RingRotorSplitDelay
import TetraStereo.Engine.RingRotorSplitLaunchNewFinite
import TetraStereo.Engine.RingRotorSplitDecode

/-!
# Two unknown launch coordinates

A scalar position record is represented without the launch frame. The exact
transition is the same independent Gaussian pair as in the known-position
comparison. The two-parameter comparison requires one kernel for all launches.
The numerical tail may include arbitrary known measurable kicks.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing
open Launch Sampled Split GaussianBound

abbrev Initial := ℝ × ℝ
abbrev Output := ℕ → Unit → ℝ

structure Matched (S : Schedule Unit) (t : ℝ) : Prop where
  time : 0 < t
  reg : S.Regular
  split : S.a 0 + S.b 0 = t
  drift : 0 < S.b 0
  free : ∀ q, S.before 0 q () = 0
  decay : S.decay () 0 = Real.exp (-t)
  noise : S.noise () 0 = noiseV t

def state (x : Initial) : Phase Unit := (fun _ => x.1, fun _ => x.2)

def record (S : Schedule Unit) (x : Initial) := S.law (state x)

def phase (t : ℝ) (x : Initial) := delayed x.1 t x.2

def Dom {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : Initial → Measure A) (Q : Initial → Measure B) : Prop :=
  ∃ κ : Kernel A B, IsMarkovKernel κ ∧ ∀ x, κ ∘ₘ P x = Q x

section
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {P : Initial → Measure A} {Q : Initial → Measure B} {R : Initial → Measure C}

theorem Dom.trans (h : Dom P Q) (g : Dom Q R) : Dom P R := by
  obtain ⟨κ,hκ,h⟩ := h
  obtain ⟨η,hη,g⟩ := g
  exact ⟨η ∘ₖ κ, inferInstance, fun x => by rw [← Measure.comp_assoc, h x, g x]⟩

theorem Dom.restrict (h : Dom P Q) (f : ℝ → Initial) :
    dominates (fun d => P (f d)) (fun d => Q (f d)) := by
  obtain ⟨κ,hκ,h⟩ := h
  exact ⟨κ,hκ,fun d => h (f d)⟩

theorem Dom.ac (h : Dom P Q) (x y : Initial) (ha : P x ≪ P y) : Q x ≪ Q y := by
  obtain ⟨κ,_,h⟩ := h
  rw [← h x,← h y]
  exact ha.comp_right κ

theorem Dom.map {f : A → B} (hf : Measurable f)
    (he : ∀ x, (P x).map f = Q x) : Dom P Q :=
  ⟨Kernel.deterministic f hf, inferInstance, fun x => by
    rw [Measure.deterministic_comp_eq_map, he]⟩

end

variable {S : Schedule Unit} {t : ℝ}

theorem Matched.hv (h : Matched S t) : 0 < noiseV t :=
  Real.sqrt_pos.mpr (velocity_variance_pos h.time)

theorem Matched.hq (h : Matched S t) : 0 < noiseQ t :=
  Real.sqrt_pos.mpr (bridge_variance_pos h.time)

theorem Matched.prob (h : Matched S t) (x : Initial) :
    IsProbabilityMeasure (record S x) :=
  Measure.isProbabilityMeasure_map (S.measurable_positions _ h.reg).aemeasurable

/-- A change d in velocity and u*d in pre-thermostat position. -/
def line (S : Schedule Unit) (u d : ℝ) : Initial := ((u - S.a 0)*d,d)

def qSlope (S : Schedule Unit) (t u : ℝ) := (u - S.a 0 + shear t) / noiseQ t

theorem Matched.phase_line (h : Matched S t) (u : ℝ) :
    ∃ s, GaussianExperiment (fun d => phase t (line S u d)) s
      (vGain t ^ 2 + qSlope S t u ^ 2) := by
  let c := qSlope S t u
  have hv := h.hv
  have hq := h.hq
  have he (d : ℝ) : phase t (line S u d) =
      ((channel (vGain t) d).prod (channel c d)).map (restorePhase 0 t) := by
    let f := fun y : ℝ => ((u-S.a 0)*d/noiseQ t) + y
    have hf : Measurable f := by unfold f; fun_prop
    have hc : (channel (qGain t) d).map f = channel c d := by
      simp only [channel,f,gaussianReal_map_const_add]
      congr 1
      unfold c qSlope qGain
      ring
    rw [← hc, ← Measure.map_id (μ := channel (vGain t) d),
      Measure.map_prod_map _ _ measurable_id hf,
      Measure.map_map (show Measurable (restorePhase 0 t) by unfold restorePhase; fun_prop)
        (measurable_id.prodMap hf)]
    unfold phase line delayed
    dsimp only
    congr 1
    funext y
    apply Prod.ext
    · rfl
    · simp only [Function.comp_apply, restorePhase, Prod.map, id, f]
      field_simp
      ring
  simp_rw [he]
  refine ⟨_, ((scalar (vGain t)).independent (scalar c)).transfer
    (F := restorePhase 0 t)
    (S := fun y => vGain t * (y.1/noiseV t) + c * ((y.2 - shear t * y.1)/noiseQ t))
    (by unfold restorePhase; fun_prop) (by fun_prop) ?_⟩
  intro y
  simp only [restorePhase, zero_add, add_sub_cancel_right,
    mul_div_cancel_left₀ _ hv.ne', mul_div_cancel_left₀ _ hq.ne']

assert_kernel_only Matched.phase_line
assert_kernel_only Dom.ac
assert_kernel_only Dom.restrict
assert_kernel_only Dom.trans
assert_kernel_only Dom.map
end TetraStereo.Engine.RingSaddle.Missing
