import TetraStereo.Engine.RingRotorSplitWienerProcess

/-! # Dilating the Brownian clock and its filtration together -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {ν : Measure Ω} {B : ℝ → Ω → ℝ}

theorem Process.dilate (H : Process ν ℱ B) {T : ℝ} (h : 0 < T) :
    ∃ ℱ', Process ν ℱ' (fun t ω => B (T*t) ω / √T) := by
  let F : Filtration ℝ m := ⟨fun t => ℱ (T*t),
    fun _ _ hst => ℱ.mono (mul_le_mul_of_nonneg_left hst h.le),fun _ => ℱ.le _⟩
  have hi (s t : ℝ) :
      (fun ω => B (T*t) ω / √T - B (T*s) ω / √T) =
        (fun x : ℝ => (√T)⁻¹ * x) ∘ (fun ω => B (T*t) ω - B (T*s) ω) := by
    funext ω
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  refine ⟨F,fun ω => by simp [H.start],?_,?_,?_,?_⟩
  · exact fun t ht => (H.adapted _ (mul_nonneg h.le ht)).div_const _
  · exact fun ω => ((H.continuous ω).comp (continuous_const.mul continuous_id)).div_const _
  · intro s t hs hst
    have hs' := mul_nonneg h.le hs
    have ht' := mul_le_mul_of_nonneg_left hst h.le
    rw [hi,← Measure.map_map (by fun_prop) ((H.meas (hs'.trans ht')).sub (H.meas hs')),
      H.increments _ _ hs' ht',gaussianReal_map_const_mul,mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr ht'),
      Real.coe_toNNReal _ (sub_nonneg.mpr hst),inv_pow,Real.sq_sqrt h.le]
    change T⁻¹ * (T*t - T*s) = t-s
    field_simp
  intro s t hs hst Y hY
  rw [hi]
  exact (H.independent _ _ (mul_nonneg h.le hs) (mul_le_mul_of_nonneg_left hst h.le)
    Y hY).comp measurable_id (measurable_id'.const_mul _)

assert_kernel_only Process.dilate
end TetraStereo.Engine.RingSaddle.Wiener
