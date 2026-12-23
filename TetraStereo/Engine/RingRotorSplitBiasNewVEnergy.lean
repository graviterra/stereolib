import TetraStereo.Engine.RingRotorSplitBiasNewVVolume
import TetraStereo.Engine.RingRotorSplitPowerShifts

/-! # Multivariate kick energy and the separated grid relation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Pointwise

variable {s : ι → ℝ} {b : ι → E →L[ℝ] ℝ}

def work (s : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (x : E) := ∑ i, cost P.κ (s i) (b i x)

theorem work_nonneg (hs : ∀ i, 0 ≤ s i) (b : ι → E →L[ℝ] ℝ) (x : E) :
    0 ≤ P.work s b x := Finset.sum_nonneg fun i _ => cost_nonneg (hs i) _ _

theorem work_zero (s : ι → ℝ) (b : ι → E →L[ℝ] ℝ) :
    P.work s b 0 = 0 := by simp [work,cost]

theorem work_flip (s : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (x y : E) :
    P.work s b (x-y) = P.work s b (y-x) := by
  rw [← neg_sub]
  simp only [work,map_neg,cost,neg_sq,abs_neg]

theorem work_triangle (hs : ∀ i, 0 ≤ s i) (b : ι → E →L[ℝ] ℝ) (x y z : E) :
    P.work s b (x-y) ≤ 4*(P.work s b (z-x)+P.work s b (z-y)) := by
  unfold work
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show x-y= -(z-x)+(z-y) by abel,map_add,map_neg]
  simpa only [cost,neg_sq,abs_neg] using
    plus_bound P.small.le P.large.le (hs i) (-(b i (z-x))) (b i (z-y))

theorem work_shrink (hs : ∀ i, 0 ≤ s i) (b : ι → E →L[ℝ] ℝ) (x : E)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    P.work s b (a • x) ≤ a^P.κ * P.work s b x := by
  unfold work
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [map_smul,smul_eq_mul]
    exact P.shrink (hs i) ha ha' _

theorem work_continuous (hs : ∀ i, 0 ≤ s i) (b : ι → E →L[ℝ] ℝ) :
    Continuous (P.work s b) := by
  unfold work
  apply continuous_finset_sum
  intro i _
  rcases (hs i).eq_or_lt with h|h
  · simp only [← h,P.cost_pure]
    exact Continuous.rpow_const (b i).continuous.abs fun _ => Or.inr P.small.le
  unfold cost
  exact Continuous.div (by fun_prop)
    (Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)) fun _ => by positivity

def packed (s : ι → ℝ) (b : ι → E →L[ℝ] ℝ) (m : ℝ) (I : Finset E) : Prop :=
  (∀ i ∈ I, ‖i‖ ≤ m) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 < P.work s b (i-j)

assert_kernel_only work_triangle
assert_kernel_only work_shrink
assert_kernel_only work_continuous
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
