import TetraStereo.Engine.RingRotorSplitPoissonBiasModel

/-!
# Constant drift from independent Gaussian increments

We keep the original probability space. Multiplication of densities in
every independent increment is the only change of measure used below.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

/-- Add a constant drift to an actual continuous version. -/
def drift (B : ℝ → Ω → ℝ) (k : ℝ) (u : ℝ) (ω : Ω) : ℝ := k*u + B u ω

def density (k t x : ℝ) := ENNReal.ofReal (exp (k*x - t*k^2/2))

@[fun_prop] theorem measurable_density (k t : ℝ) : Measurable (density k t) := by
  unfold density
  fun_prop

theorem gaussian_drift (k : ℝ) (ht : 0 ≤ t) :
    (gaussianReal 0 t.toNNReal).map (fun x => k*t + x) =
      (gaussianReal 0 t.toNNReal).withDensity (density k t) := by
  rcases eq_or_lt_of_le ht with rfl|ht'
  · simp [gaussianReal_zero_var, density, dirac_withDensity]
  have hv := (Real.toNNReal_pos.mpr ht').ne'
  rw [gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv, ← withDensity_mul _ (measurable_gaussianPDF ..)
      (measurable_density ..)]
  congr 1
  funext x
  simp only [Pi.mul_apply, density, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  simp only [gaussianPDFReal, Real.coe_toNNReal _ ht, mul_assoc, ← Real.exp_add]
  congr 3
  field_simp
  ring

theorem density_map {A : Type*} [MeasurableSpace A] {F : Ω → A} {f : A → ℝ≥0∞}
    (μ : Measure Ω) (hF : Measurable F) (hf : Measurable f) :
    (μ.withDensity (fun x => f (F x))).map F = (μ.map F).withDensity f := by
  ext S hS
  rw [Measure.map_apply hF hS, withDensity_apply _ (hF hS), withDensity_apply _ hS,
      setLIntegral_map hS hf hF]

theorem Process.indep_past (P : Process μ ℱ B) (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Type*} [MeasurableSpace A] {Y : Ω → A} (hY : Measurable[ℱ s] Y) :
    IndepFun Y (fun ω => B t ω - B s ω) μ := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro U V hU hV
  let y := (Y ⁻¹' U).indicator (fun _ => (1:ℝ))
  have hy : Measurable[ℱ s] y := measurable_const.indicator (hY hU)
  have he : y ⁻¹' {1} = Y ⁻¹' U := by ext; simp [y,indicator]
  simpa only [he] using (P.independent _ _ hs hst y hy).measure_inter_preimage_eq_mul
    {1} V (measurableSet_singleton _) hV

assert_kernel_only gaussian_drift
assert_kernel_only Process.indep_past
end TetraStereo.Engine.RingSaddle.Wiener
