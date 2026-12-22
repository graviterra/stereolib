import TetraStereo.Engine.RingRotorSplitResolutionDeficiency

/-! # A clipped estimate simulates the full upper curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Resolution

open Wiener

structure Accurate (V : ℝ → Measure ℝ) (f : ℝ → ℝ) (b : ℝ) : Prop where
  meas : Measurable f
  lower : ∀ u, 1 ≤ f u
  mse : ∀ δ ∈ Icc (1:ℝ) 2, Integrable (fun y => (f y - δ)^2) (V δ) ∧
    (∫ y, (f y - δ)^2 ∂V δ) ≤ b

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ]
  {V : ℝ → Measure ℝ} [∀ δ, IsProbabilityMeasure (V δ)]
  {f : ℝ → ℝ} {a b : ℝ}

omit [∀ δ, IsProbabilityMeasure (V δ)] in
theorem Accurate.kernel (h : Accurate V f b) (P : Process μ ℱ B) :
    ∃ K : Kernel ℝ RangeData, IsMarkovKernel K ∧ ∀ u, K u = P.curveLaw (f u) := by
  have hm : Measurable (fun u => P.curveLaw (f u)) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have hl : LipschitzWith 1 (fun d : Ici (1:ℝ) => (P.curveLaw d).real E) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa [Real.dist_eq,Subtype.dist_eq] using P.tv_one y.property x.property hE
    have he : Measurable (fun u => (⟨f u,h.lower u⟩ : Ici (1:ℝ))) := h.meas.subtype_mk
    have hh := (hl.continuous.measurable.comp he).ennreal_ofReal
    simpa [Function.comp_def,ofReal_measureReal] using hh
  exact ⟨⟨_,hm⟩,⟨fun u => P.curveLaw_prob (f u)⟩,fun _ => rfl⟩

theorem Accurate.simulate (h : Accurate V f b) (P : Process μ ℱ B)
    (ha : 0 < a) (hb : b ≤ a^2) : deficiency V P.curveLaw ≤ a := by
  obtain ⟨K,hK,hf⟩ := h.kernel P
  apply upper
  refine ⟨ha.le,K,hK,?_⟩
  intro δ hd E hE
  let t (y : ℝ) := (K y).real E
  let c := (P.curveLaw δ).real E
  have hi : Integrable t (V δ) := by
    refine (integrable_const (1:ℝ)).mono ((K.measurable_coe hE).ennreal_toReal.aestronglyMeasurable) ?_
    exact ae_of_all _ fun u => by
      simp only [t,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,abs_one]
      exact measureReal_le_one
  have hm := h.mse δ hd
  have hbound : (∫ y, 2*a*|t y-c| ∂V δ) ≤ ∫ y, a^2+(f y-δ)^2 ∂V δ := by
    refine integral_mono ((hi.sub (integrable_const c)).abs.const_mul _) ((integrable_const _).add hm.1) ?_
    intro y
    have hl : |t y - c| ≤ |f y - δ| := by
      unfold t c
      rw [hf]
      exact P.tv_one hd.1 (h.lower _) hE
    change 2*a*|t y-c| ≤ a^2+(f y-δ)^2
    nlinarith [sq_nonneg (a - |f y - δ|),sq_abs (f y-δ)]
  rw [integral_const_mul,integral_add (integrable_const _) hm.1,integral_const] at hbound
  simp only [probReal_univ,one_smul] at hbound
  have h₁ : (∫ y, |t y-c| ∂V δ) ≤ a := by
    apply le_of_mul_le_mul_left _ ha
    linarith [hm.2]
  have h₂ := norm_integral_le_integral_norm (μ := V δ) (fun y => t y - c)
  rw [integral_sub hi (integrable_const _),integral_const] at h₂
  simp only [probReal_univ,one_smul,Real.norm_eq_abs] at h₂
  rw [measureReal_def, Measure.bind_apply hE K.aemeasurable,
    ← integral_toReal (K.measurable_coe hE).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  exact h₂.trans h₁

assert_kernel_only Accurate.kernel
assert_kernel_only Accurate.simulate
end TetraStereo.Engine.RingSaddle.Resolution
