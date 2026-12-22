import TetraStereo.Engine.RingRotorSplitBiasNewShiftTV

/-! # Uniform TV bound for nearby finite arrays with independent Gaussian perturbations -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open Launch.FiniteShift
variable [IsProbabilityMeasure μ] {ε : ℝ} {P : Process μ ℱ B}
  {I : Type} [Fintype I] {q : I → Ioi (0:ℝ)} {σ : ℝ}

def blur (σ : ℝ) (x z : I → ℝ) := fun i => x i + σ*z i

omit [Fintype I] in
theorem blur_meas (σ : ℝ) (x : I → ℝ) : Measurable (blur σ x) := by
  unfold blur
  fun_prop

def addNoise (I : Type) [Fintype I] (σ : ℝ) : Kernel (I → ℝ) (I → ℝ) where
  toFun x := (standard I).map (blur σ x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp only [Measure.map_apply (blur_meas ..) hE]
    have hm : Measurable (fun p : (I → ℝ) × (I → ℝ) => blur σ p.1 p.2) := by
      unfold blur
      fun_prop
    exact measurable_measure_prodMk_left (hm hE)

instance addNoise_prob (I : Type) [Fintype I] (σ : ℝ) : IsMarkovKernel (addNoise I σ) :=
  ⟨fun x => Measure.isProbabilityMeasure_map (blur_meas σ x).aemeasurable⟩

theorem blur_tv {x y : I → ℝ} (hs : 0 < σ) (he' : 0 ≤ ε) (h : ∀ i, |x i - y i| ≤ ε)
    {E : Set (I → ℝ)} (he : MeasurableSet E) :
    |(addNoise I σ x).real E - (addNoise I σ y).real E| ≤
      √(Fintype.card I) * ε / (2*σ) := by
  let k (i : I) := (x i - y i) / σ
  have ht := shift_tv k ((blur_meas σ y) he)
  rw [Launch.FiniteShift.law,map_measureReal_apply (measurable_translate ..) ((blur_meas σ y) he),
    ← preimage_comp] at ht
  have hp : blur σ y ∘ translate k 1 = blur σ x := by
    ext z i
    simp only [Function.comp_apply,blur,translate,k,one_mul]
    field_simp
    ring
  rw [hp,← map_measureReal_apply (blur_meas σ x) he,
    ← map_measureReal_apply (blur_meas σ y) he] at ht
  apply ht.trans
  have hh : energy k ≤ (Fintype.card I:ℝ) * (ε/σ)^2 := by
    calc
      energy k ≤ ∑ _ : I, (ε/σ)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs (k i)]
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [show k i = (x i-y i)/σ from rfl,abs_div,abs_of_pos hs]
        exact div_le_div_of_nonneg_right (h i) hs.le
      _ = _ := by simp
  apply (div_le_div_of_nonneg_right (sqrt_le_sqrt hh) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [sqrt_mul (by positivity),sqrt_sq (div_nonneg he' hs.le)]
  ring

assert_kernel_only blur_tv
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
