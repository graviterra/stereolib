import TetraStereo.Engine.RingRotorSplitMatrixMemory
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries

/-! # Inverse-square-root turns, summation by parts and harmonic centering -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : ℕ → Ω → ℝ} {l : ℝ}

open Real

def basisTurn (n : ℕ) := 1 / √((n:ℝ)+1)

def amplitude (ω : ℝ) (n : ℕ) := ω * basisTurn n

lemma basis_small : Tendsto basisTurn atTop (𝓝 0) := by
  unfold basisTurn
  refine tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ?_)
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

lemma basis_decreasing (n : ℕ) : basisTurn (n+1) ≤ basisTurn n := by
  unfold basisTurn
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by push_cast; linarith))

lemma basis_variation : Summable (fun n => basisTurn n - basisTurn (n+1)) := by
  refine summable_of_sum_range_le (c := basisTurn 0)
    (fun n => sub_nonneg.mpr (basis_decreasing n)) fun n => ?_
  rw [sum_range_sub']
  exact sub_le_self _ (by unfold basisTurn; positivity)

lemma amplitude_fourth (ω : ℝ) : Summable (fun n => |amplitude ω n|^4) := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left (ω^4)
  refine ht.congr fun n => ?_
  simp only [amplitude,basisTurn,Nat.cast_add,Nat.cast_one,show (4:ℕ) = 2*2 by rfl,pow_mul,sq_abs,
    mul_pow,div_pow,Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1),one_pow]

lemma amplitude_harmonic (ω : ℝ) (n : ℕ) :
    ∑ j ∈ range n, amplitude ω j^2 = ω^2 * (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,harmonic_succ,amplitude,basisTurn,mul_pow,div_pow,one_pow,
      Real.sq_sqrt (by positivity)]
    push_cast
    ring

lemma partial_summation (ω : ℝ) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    ∃ c, Tendsto (fun n => ∑ j ∈ range n, amplitude ω j*(f (j+1)-f j)) atTop (𝓝 c) := by
  have hs : Summable (fun n => (basisTurn n - basisTurn (n+1))*f (n+1)) := by
    refine basis_variation.of_norm_bounded_eventually_nat ?_
    filter_upwards [((hf.comp (tendsto_add_atTop_nat 1)).norm).eventually
      (ge_mem_nhds (by simp : ‖(0:ℝ)‖ < 1))] with n hn
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (basis_decreasing n))]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (basis_decreasing n)) hn
  have ht := (((basis_small.mul hf).sub_const (basisTurn 0*f 0)).add
    hs.hasSum.tendsto_sum_nat).const_mul ω
  refine ⟨_,ht.congr fun n => ?_⟩
  rw [← sum_range_sub (fun i => basisTurn i*f i),← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by unfold amplitude; ring

assert_kernel_only partial_summation
assert_kernel_only amplitude_harmonic
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
