import TetraStereo.Engine.RingRotorSplitKineticBlocks

/-! # Standardization of both innovations, without deleting the position residual -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

theorem hv (ht : 0 < t) : 0 < noiseV t := sqrt_pos.mpr (velocity_variance_pos ht)
theorem hq (ht : 0 < t) : 0 < noiseQ t := sqrt_pos.mpr (bridge_variance_pos ht)
theorem hc (ht : 0 < t) : 0 < shear t :=
  div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))) (by positivity)

theorem standard {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 a.toNNReal).map (fun y => (√a)⁻¹*y) = normal := by
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul,NNReal.coe_one,Real.coe_toNNReal _ ha.le,
    inv_pow,sq_sqrt ha.le]
  exact inv_mul_cancel₀ ha.ne'

def scale (t : ℝ) := Prod.map (fun x => (noiseV t)⁻¹*x) (fun x => (noiseQ t)⁻¹*x)

@[fun_prop] theorem scale_meas (t : ℝ) : Measurable (scale t) := by unfold scale; fun_prop

def white (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) (j : ℕ) :=
  scale t (block B (j*t) t ω)

omit [IsProbabilityMeasure μ] in
theorem white_known (H : Wiener.Process μ ℱ B) (ht : 0 < t) {j i : ℕ} (hj : j < i) :
    Measurable[ℱ (i*t)] (fun ω => white B t ω j) := by
  have hi : (j:ℝ)*t+t ≤ i*t := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) ht.le
  exact (scale_meas t).comp ((block_known H (by positivity : 0 ≤ (j:ℝ)*t) ht.le).mono
    (ℱ.mono hi) le_rfl)

omit [IsProbabilityMeasure μ] in
theorem white_meas (H : Wiener.Process μ ℱ B) (ht : 0 < t) : Measurable (white B t) :=
  measurable_pi_lambda _ fun j => (white_known H ht (Nat.lt_succ_self j)).mono (ℱ.le _) le_rfl

theorem white_law (H : Wiener.Process μ ℱ B) (ht : 0 < t) (j : ℕ) :
    μ.map (fun ω => white B t ω j) = normal.prod normal := by
  change μ.map (scale t ∘ block B (j*t) t) = _
  have hs : 0 ≤ (j:ℝ)*t := by positivity
  rw [← Measure.map_map (scale_meas t) ((block_known H hs ht.le).mono (ℱ.le _) le_rfl),
    block_law H hs ht,scale,← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    noiseV,noiseQ,standard (velocity_variance_pos ht),standard (bridge_variance_pos ht)]

assert_kernel_only white_law
end TetraStereo.Engine.RingSaddle.Kinetic
