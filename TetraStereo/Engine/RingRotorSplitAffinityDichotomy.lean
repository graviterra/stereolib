import TetraStereo.Engine.RingRotorSplitAffinitySingular
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Product law dichotomy from ordinary coordinate densities -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Affinity

variable {X : Type*} [MeasurableSpace X]
variable {p q : ℕ → Measure X} {u : ℕ → X → ℝ}
    [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)]


structure Density (μ P : Measure X) (f : X → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  positive : ∀ᵐ x ∂μ, 0 < f x
  integrable : Integrable f μ
  law : P = μ.withDensity fun x => ENNReal.ofReal (f x)

def ratio (f g : X → ℝ) (x : X) := √(g x) / √(f x)
def overlap (μ : Measure X) (f g : X → ℝ) := ∫ x, √(f x * g x) ∂μ

variable {μ P Q : Measure X} {f g : X → ℝ}

theorem Density.tilt (a : Density μ P f) (b : Density μ Q g) :
    Tilt P Q (ratio f g) := by
  have he : (fun x => (ENNReal.ofReal (f x)).toReal • (ratio f g x)^2) =ᵐ[μ] g := by
    filter_upwards [a.positive] with x hx
    rw [ENNReal.toReal_ofReal hx.le,smul_eq_mul,ratio,div_pow,
      Real.sq_sqrt (b.nonneg x),Real.sq_sqrt hx.le]
    field_simp
  refine ⟨b.meas.sqrt.div a.meas.sqrt,fun x => div_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _),?_,?_⟩
  · rw [a.law, integrable_withDensity_iff_integrable_smul' a.meas.ennreal_ofReal (by simp)]
    exact b.integrable.congr he.symm
  · intro A hA
    rw [a.law,b.law,measureReal_def,density b.integrable b.nonneg hA,
      ENNReal.toReal_ofReal (integral_nonneg b.nonneg),
      setIntegral_withDensity_eq_setIntegral_toReal_smul a.meas.ennreal_ofReal (by simp) _ hA]
    exact integral_congr_ae (ae_restrict_of_ae he.symm)

theorem Density.affinity (a : Density μ P f) (_b : Density μ Q g) :
    (∫ x, ratio f g x ∂P) = overlap μ f g := by
  rw [a.law,integral_withDensity_eq_integral_toReal_smul a.meas.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards [a.positive] with x hx
  rw [ENNReal.toReal_ofReal hx.le,smul_eq_mul,ratio,Real.sqrt_mul hx.le]
  have hz := Real.sqrt_pos.mpr hx
  field_simp
  rw [Real.sq_sqrt hx.le,mul_comm]

theorem dichotomy {m : ℕ → Measure X} {f g : ℕ → X → ℝ}
    (a : ∀ i, Density (m i) (p i) (f i)) (b : ∀ i, Density (m i) (q i) (g i)) :
    let H := fun i => 1 - overlap (m i) (f i) (g i)
    (Summable H → Measure.infinitePi p ≪ Measure.infinitePi q ∧
      Measure.infinitePi q ≪ Measure.infinitePi p) ∧
    (¬ Summable H → Measure.infinitePi p ⟂ₘ Measure.infinitePi q) := by
  intro H
  have hf : loss p (fun i => ratio (f i) (g i)) = H := by
    ext i
    exact congrArg (fun t => 1-t) ((a i).affinity (b i))
  have hg : loss q (fun i => ratio (g i) (f i)) = H := by
    ext i
    unfold loss H
    rw [(b i).affinity (a i)]
    simp only [overlap,mul_comm]
  refine ⟨fun hs => ⟨absolute (fun i => (b i).tilt (a i)) (hg.symm ▸ hs),
    absolute (fun i => (a i).tilt (b i)) (hf.symm ▸ hs)⟩,
    fun hs => singular (fun i => (a i).tilt (b i)) (hf.symm ▸ hs)⟩

assert_kernel_only Density.tilt
assert_kernel_only Density.affinity
assert_kernel_only dichotomy
end TetraStereo.Engine.RingSaddle.Affinity
