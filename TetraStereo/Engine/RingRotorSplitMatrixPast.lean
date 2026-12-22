import TetraStereo.Engine.RingRotorSplitMatrixRotate
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Independence.Integration

/-! # The past of independent sign variables and centered predictable stakes -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : ℕ → Ω → ℝ} {l : ℝ}

/-- A sequence of independent signs with a common mean, including the deterministic endpoints. -/
structure Signs (μ : Measure Ω) (R : ℕ → Ω → ℝ) (l : ℝ) : Prop where
  meas : ∀ n, Measurable (R n)
  sign : ∀ n x, |R n x| = 1
  indep : iIndepFun R μ
  mean : ∀ n, (∫ x, R n x ∂μ) = l

namespace Signs
variable (H : Signs μ R l)

def past : Filtration ℕ m where
  seq n := ⨆ j ∈ Set.Iio n, MeasurableSpace.comap (R j) inferInstance
  mono' := by
    intro i j hij
    exact iSup_le fun k => iSup_le fun hk =>
      le_iSup₂_of_le k (show k ∈ Set.Iio j from lt_of_lt_of_le hk hij) le_rfl
  le' n := iSup_le fun j => iSup_le fun _ => (H.meas j).comap_le

omit [IsProbabilityMeasure μ] in
lemma current (n : ℕ) : Measurable[H.past (n+1)] (R n) :=
  Measurable.of_comap_le (le_iSup₂_of_le n (show n ∈ Set.Iio (n+1) from Nat.lt_succ_self _) le_rfl)

omit [IsProbabilityMeasure μ] in
lemma independent (n : ℕ) {Y : Ω → ℝ} (hy : Measurable[H.past n] Y) :
    IndepFun Y (R n) μ := by
  have hst : Disjoint (Set.Iio n) ({n} : Set ℕ) := by simp
  have ht := indep_iSup_of_disjoint (fun i => (H.meas i).comap_le) H.indep.iIndep hst
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left ht hy.comap_le)
    (le_iSup₂_of_le n (Set.mem_singleton n) le_rfl)

include H

lemma centered (n : ℕ) : (∫ x, R n x - l ∂μ) = 0 := by
  have hr : Integrable (R n) μ := (integrable_const (1:ℝ)).mono'
    (H.meas n).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,H.sign])
  rw [integral_sub hr (integrable_const _),H.mean,integral_const,probReal_univ,one_smul,sub_self]

lemma mean_bound : |l| ≤ 1 := by
  rw [← H.mean 0,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [Real.norm_eq_abs,H.sign]

lemma cancel (n : ℕ) {Y : Ω → ℝ} (hy : Measurable[H.past n] Y) :
    (∫ x, Y x * (R n x - l) ∂μ) = 0 := by
  have hi := (H.independent n hy).comp measurable_id (show Measurable (fun x : ℝ => x-l) by fun_prop)
  have hm : Measurable Y := hy.mono (H.past.le n) le_rfl
  have h : IndepFun Y (fun x => R n x - l) μ := hi
  rw [h.integral_fun_mul_eq_mul_integral hm.aestronglyMeasurable
    ((H.meas n).sub measurable_const).aestronglyMeasurable,H.centered n,mul_zero]

lemma cancel_on (n : ℕ) {Y : Ω → ℝ} (hy : Measurable[H.past n] Y)
    {s : Set Ω} (hs : MeasurableSet[H.past n] s) :
    (∫ x in s, Y x * (R n x - l) ∂μ) = 0 := by
  rw [← integral_indicator (H.past.le n s hs)]
  simp only [Set.indicator_mul_left]
  exact H.cancel n (hy.indicator hs)

assert_kernel_only cancel
assert_kernel_only cancel_on
end Signs
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
