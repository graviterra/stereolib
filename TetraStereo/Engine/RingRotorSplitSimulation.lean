import TetraStereo.Engine.RingRotorSplitForced
import Mathlib.Probability.Kernel.CondDistrib

/-! # Gaussian experiments and simulation of records

The reconstruction kernel is the conditional law at launch zero. The
same kernel works for every launch, including at precision zero. -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
variable {P : ℝ → Measure A} {Q : ℝ → Measure B} {s : A → ℝ} {t : B → ℝ} {i j : ℝ}

def dominates (P : ℝ → Measure A) (Q : ℝ → Measure B) :=
  ∃ κ : Kernel A B, IsMarkovKernel κ ∧ ∀ d, κ ∘ₘ P d = Q d

theorem dominates.trans {C : Type} [MeasurableSpace C] {R : ℝ → Measure C}
    (h : dominates P Q) (k : dominates Q R) : dominates P R := by
  obtain ⟨κ,hκ,h⟩ := h
  obtain ⟨η,hη,k⟩ := k
  exact ⟨η ∘ₖ κ, inferInstance, fun d => by rw [← Measure.comp_assoc, h d, k d]⟩

theorem dominates.map {f : A → B} (hf : Measurable f) (he : ∀ d, (P d).map f = Q d) :
    dominates P Q :=
  ⟨Kernel.deterministic f hf, inferInstance, fun d => by
    rw [Measure.deterministic_comp_eq_map, he d]⟩

def observation (j d : ℝ) := gaussianReal (j*d) j.toNNReal

theorem GaussianExperiment.reduce (h : GaussianExperiment P s j) :
    dominates P (observation j) := dominates.map h.meas h.statistic

theorem GaussianExperiment.reconstruct [StandardBorelSpace A] [Nonempty A]
    [IsProbabilityMeasure (P 0)] (h : GaussianExperiment P s j) :
    dominates (observation j) P := by
  refine ⟨condDistrib id s (P 0), inferInstance, fun d => ?_⟩
  unfold observation
  rw [← h.statistic, h.density d, map_density _ h.meas (tilt_meas ..)]
  ext U hU
  have hI : Measurable (U.indicator (1 : A → ℝ≥0∞)) := measurable_const.indicator hU
  let f : ℝ × A → ℝ≥0∞ := fun p => tilt d j p.1 * U.indicator 1 p.2
  have hf : Measurable f := ((tilt_meas d j).comp measurable_fst).mul (hI.comp measurable_snd)
  have he := Measure.lintegral_compProd (μ := (P 0).map s)
    (κ := condDistrib id s (P 0)) hf
  rw [compProd_map_condDistrib measurable_id.aemeasurable, lintegral_map hf
    (h.meas.prodMk measurable_id)] at he
  rw [Measure.bind_apply hU (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ (tilt_meas ..) (Kernel.measurable_coe _ hU),
    ← lintegral_indicator_one hU, lintegral_withDensity_eq_lintegral_mul _
      (f := fun y => tilt d j (s y)) ((tilt_meas ..).comp h.meas) hI]
  simp only [f, id_eq, lintegral_const_mul _ hI, lintegral_indicator_one hU] at he
  exact he.symm


theorem augment (P : ℝ → Measure A) [∀ d, IsProbabilityMeasure (P d)]
    (μ : Measure B) [IsProbabilityMeasure μ] : dominates P (fun d => (P d).prod μ) := by
  refine ⟨Kernel.id ×ₖ Kernel.const A μ, inferInstance, fun d => ?_⟩
  rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]

instance observation_prob (i d : ℝ) : IsProbabilityMeasure (observation i d) := by
  unfold observation
  infer_instance

theorem degrade (hj : 0 ≤ j) (hi : j ≤ i) : dominates (observation i) (observation j) := by
  by_cases hi0 : i = 0
  · have h : j = i := le_antisymm hi (hi0.symm ▸ hj)
    subst j
    exact dominates.map measurable_id (fun _ => Measure.map_id)
  have hp := lt_of_le_of_ne (hj.trans hi) (Ne.symm hi0)
  let c := j/i
  have hc : 0 ≤ j - c^2*i := by
    unfold c
    field_simp
    nlinarith
  let ν := gaussianReal 0 (j - c^2*i).toNNReal
  apply (augment (observation i) ν).trans
  apply dominates.map (f := fun p => c*p.1+p.2) (by fun_prop)
  intro d
  have he := Measure.map_prod_map (observation i d) ν
    (measurable_id'.const_mul c) measurable_id
  rw [Measure.map_id, observation, gaussianReal_map_const_mul] at he
  have he' := congrArg (Measure.map (fun p : ℝ × ℝ => p.1+p.2)) he.symm
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at he'
  refine he'.trans (gaussianReal_conv_gaussianReal.trans ?_)
  rw [observation, add_zero, show c*(i*d) = j*d by unfold c; field_simp]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hp.le,
    Real.coe_toNNReal _ hc, Real.coe_toNNReal _ hj]
  dsimp
  ring

theorem GaussianExperiment.compare [StandardBorelSpace B] [Nonempty B]
    [IsProbabilityMeasure (Q 0)] (h : GaussianExperiment P s i)
    (k : GaussianExperiment Q t j) (hle : j ≤ i) : dominates P Q :=
  (h.reduce.trans (degrade k.nonneg hle)).trans k.reconstruct


theorem GaussianExperiment.independent [∀ d, IsProbabilityMeasure (P d)]
    [∀ d, IsProbabilityMeasure (Q d)] (h : GaussianExperiment P s i)
    (k : GaussianExperiment Q t j) :
    GaussianExperiment (fun d => (P d).prod (Q d)) (fun y => s y.1 + t y.2) (i+j) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, (h.meas.comp measurable_fst).add
    (k.meas.comp measurable_snd), fun d => ?_, fun d => ?_⟩
  · rw [h.density d, k.density d, prod_withDensity
      (f := fun x => tilt d i (s x)) (g := fun x => tilt d j (t x))
      ((tilt_meas ..).comp h.meas) ((tilt_meas ..).comp k.meas)]
    congr 1
    funext y
    simp only [tilt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · have he := Measure.map_prod_map (P d) (Q d) h.meas k.meas
    rw [h.statistic, k.statistic] at he
    have he' := congrArg (Measure.map (fun p : ℝ × ℝ => p.1+p.2)) he.symm
    rw [Measure.map_map (by fun_prop) (h.meas.prodMap k.meas)] at he'
    refine he'.trans (gaussianReal_conv_gaussianReal.trans ?_)
    rw [add_mul, Real.toNNReal_add h.nonneg k.nonneg]

